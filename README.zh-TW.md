# zeno-filter

[English](README.md)

給 64 位元 digest 用的近似成員查詢 filter，能以小步幅原地擴張。放在昂貴的儲存層前面，省掉對不存在的 key 的查詢。

- **不漏報**　只要插入、刪除、擴張都合法，仍存在的 digest 查詢一定回 `true`。
- **擴張不必另建一張表**　每一步都在原有記憶體內改寫。16 位元槽實測額外峰值低於 0.1%，另建新表則要 52–95%。
- **分段擴張**　一次倍增可拆成 1、2、3、4 或 8 步，容量更貼近實際資料量。
- **可刪除**　支援重複插入，前提是你確知該 digest 存在。
- 全部是 safe Rust，沒有相依套件。

這是 Hyuhng Min Kim、Navid Eslami、Niv Dayan 所提 *Zeno Filter*（[PACMMOD 4(3), 2026](https://doi.org/10.1145/3802128)）的獨立 Rust 實作，不是作者的程式碼。與論文不同之處見 [docs/decisions.md](docs/decisions.md)。

**狀態：發行候選，尚未發布。** 已驗證與未驗證的項目列在[下方](#驗證了什麼)。

## 用法

```rust
use zeno_filter::{Config, ZenoFilter};

// 初始 2^8 個槽、每槽 12 位元，每次倍增分四步。
let mut filter = ZenoFilter::new(Config::new(8, 12, 4))?;
let digest = 0x91ab_f37d_1020_0042; // 由你自己的 64 位元雜湊產生

filter.insert_hash(digest)?;
assert!(filter.may_contain_hash(digest));

filter.remove_known_hash(digest)?;
assert!(filter.is_empty());
# Ok::<(), zeno_filter::Error>(())
```

完整接在儲存層前面的寫法見 [examples/negative_cache.rs](examples/negative_cache.rs)，步數的影響見 [examples/growth.rs](examples/growth.rs)。

## 使用約定

1. **先雜湊**　傳入完整且均勻的 64 位元 digest，並始終使用同一個雜湊函式和 seed。直接傳遞增 ID，或開頭位元相同的 digest，會讓所有操作變慢。
2. **每次插入都算一份**　同一個 digest 插入兩次，就要刪兩次。不可因為查詢已回 `true` 就略過插入。
3. **只刪能證明存在的 digest**　例如儲存層剛刪掉的那筆。只憑查詢為真就刪除，可能刪到別的 digest，之後便無法保證不漏報。
4. **`true` 只代表「可能有」**　仍要查儲存層。

filter 只是一般的記憶體內物件，要共用就包進 `RwLock`。它不保存 key，也沒有檔案格式；重新啟動或更換雜湊函式時，請由儲存層重建。

## 選擇參數

`Config::new(q, slot_bits, growth_steps)`：

| 參數 | 意義 | 建議起點 |
|---|---|---|
| `q` | 初始 `2^q` 個槽，6–40 | 8–12，之後會自行擴張 |
| `slot_bits` | 每槽位元數，4–32 | 參考下表 |
| `growth_steps` | 每次倍增的步數：1、2、3、4、8 | 2 或 4 |

預設的 `Regime::Fixed` 每倍增一次，舊項目就少記一個位元。負載為 `α`、倍增 `p` 次後，誤報率約為 `α · (p/2 + 1) · 2^-(slot_bits - 1)`。`Regime::Widening` 會隨倍增加寬槽位，誤報率上升較慢，但每個 key 佔用的記憶體會增加。以下是從 2⁸ 槽開始、每次倍增分兩步、插入 2²⁰ 個 key 後的實測：

| `slot_bits` | fixed 誤報率 | fixed 位元/key | widening 誤報率 | widening 位元/key |
|---|---|---|---|---|
| 8 | 6.5% | 14.6 | 1.4% | 23.2 |
| 12 | 0.42% | 20.3 | 0.088% | 28.9 |
| 16 | 0.026% | 26.0 | 0.0056% | 34.6 |

若事先知道最終數量，直接把 `q` 設得夠大：項目保有全部位元，也不必擴張。

## 實測

在 Apple M4 Pro 上插入 2²⁰ 筆，16 位元槽，從 2⁸ 槽開始。時間是 CPU 時間，包含擴張與雜湊：

| | 每次插入 | 最長一步擴張 | 查到／查無 | 峰值 bits/key | 誤報率 |
|---|---|---|---|---|---|
| 每次倍增 1 步 | 159 ns | 34 ms | 44／28 ns | 47.4 | 0.019% |
| 2 步 | 185 ns | 23 ms | 52／36 ns | 33.5 | 0.026% |
| 4 步 | 251 ns | 26 ms | 51／35 ns | 28.2 | 0.030% |
| 8 步 | 377 ns | 28 ms | 51／35 ns | 25.9 | 0.033% |
| 1 步，另建新表 | 210 ns | 61 ms | 45／27 ns | 71.1 | – |
| 官方 C++，4 步 | 754 ns | 101 ms | 63／43 ns | 30.1 | 0.032% |
| 一開始就配置足夠大小 | 61 ns | 無 | 42／26 ns | 36.7 | 0.0015% |
| 可擴充 Bloom filter | 34 ns | 無 | 46／139 ns | 68.4 | 0.036% |

步數越多越省記憶體。超過 2 步後，最長停頓不會再縮短，因為每一步都要改寫整張表。官方 C++ 在這台機器上用不到 x86 向量指令。量測方法、其他規模與工作負載，以及本 crate 較差的情況，見 [docs/benchmarks.md](docs/benchmarks.md)（英文）。

## 限制

- **擴張是同步的**　觸發擴張的那次插入要等整步做完，時間與表格大小成正比，沒有硬即時上限。
- **步數越多，搬移越多**　每次倍增分 8 步，每筆約搬 12 次；分 1 步約搬 2 次。
- **digest 偏斜時很慢**　所有操作的時間都與最長叢集成正比。半數 digest 擠在十六分之一的範圍時，4,096 筆下每次插入 0.7 µs，65,536 筆下 8 µs，刪除 21 µs。
- 誤報率不是定值，會隨倍增次數改變，而且假設 digest 與 filter 內容無關。對方若能自選 key 並觀察答案，它不提供防護。
- 最後一份刪除後，查詢仍可能為真，直到下次倍增才清理乾淨。
- 表格不會縮小。
- `q + slot_bits - 1` 不能超過 64，`q` 不能超過 40。超過時插入會回錯誤，內容不變。
- 僅支援 64 位元平台。

## 驗證了什麼

| 項目 | 方法 |
|---|---|
| 不漏報 | 以 Lean 4 證明演算法模型，涵蓋槽碼、void 標記、延遲刪除和原地擴張 |
| 程式符合模型 | 靠測試，不是證明：兩邊執行相同操作並逐槽比對；另有兩個獨立模型同步執行；小範圍窮舉；fuzz |
| 出錯時不損壞 | 讓每一次記憶體配置輪流失敗 |
| 測試抓得到錯 | 17 種刻意植入的錯誤全部被抓到 |

已在 Apple Silicon、macOS、Rust 1.97 驗證。**尚未驗證：** Linux、x86-64，以及宣告的最低版本 Rust 1.85（只用 lint 檢查過）。定理與程式的對應，以及兩者之間的落差，見 [lean/REFINEMENT.md](lean/REFINEMENT.md)。

## 開發

```bash
./scripts/check.sh candidate
```

這會執行基準與長時間測試以外的所有檢查，需要 stable Rust、Python 3.9+，以及透過 elan 安裝的 Lean 4.36.0。設計說明、測試計畫與基準規則在 [docs/](docs/)。目前進度見 [STATUS.md](STATUS.md)。

## 授權

採 [MIT](LICENSE-MIT) 或 [Apache License 2.0](LICENSE-APACHE) 雙重授權，使用者可任選其一。

除非另行聲明，依 Apache-2.0 定義有意提交並納入本專案的貢獻，一律以上述方式雙重授權，不附加其他條件。

`reference/upstream` 內的官方 C++ 程式採 BSD-3-Clause，只用於對照，不包含在本套件內。見 [NOTICE.md](NOTICE.md)。
