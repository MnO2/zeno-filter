# 實作里程碑

依序推進，完成條件含獨立測試和對應證明。每階段更新 STATUS.md，細節加到 docs/history.md。M1 起候選煙霧測試預期綠燈，但通過不等於已完成後續結構。

`[x]` 完成，`[~]` 本機能做的已完成、退出條件尚有缺口，`[ ]` 未完成。

| 狀態 | 工作 | 退出條件 |
|---|---|---|
| [x] M0 | 規格、前綴 oracle、Lean 基礎、C++ probe | bootstrap 與預設 reference 通過，已保存 4/4 反例。 |
| [x] M1 | Rust API、精確幾何、簡單 prefix multiset | 自行實作獨立 reference backend，保存出生 token，按最長匹配刪除，正確追蹤 epoch 和位寬。接上 tests/contract.rs，T01–02、T06、P1–2、candidate 綠燈。此階段可暫用 len 當負載估算。 |
| [x] M2 | 非壓縮 runs + out-of-place | 完整模擬 intermediate stretch、sacrifice、widening、void interval eager delete、錯誤契約。逐步比較 M1。T05–07。留下 bench-only 對照。 |
| [x] M3 | packed RSQF | 64 slots、counter、rank/select、位移、offset、尾端、validator，T03–04、P3–4。物理 used 取代估算。 |
| [x] M4 | 自定界 void | 先完成 eager，移除持久側表，Fig.8–9、T07、T10、P5 前半。所有結構變更通過 validate。 |
| [x] M5 | Lazy delete 與 cleanup | 寫清狀態表、placeholder、缺口、逆序 stack，與 eager 隨機差分，P5 完成。若卡住，明列仍為 eager，繼續能獨立推進的里程碑。 |
| [x] M6 | Directory 與原地擴張 | 分開做 intermediate、period、widening。T08–09、P6，故障注入和 allocation 證據。不得靠全表複製過關。 |
| [~] M7 | 品質與量測 | T11、P7、Lean/Rust 對應、CI、fuzz、mutation、E1–E5 和 E7 可用對照，圖表與重跑指令。E6/E8 依環境記未驗項目。**本機部分完成；CI（Linux、macOS）與 nightly 已通過，Linux 的效能尚未量測。** |
| [~] M8 | 發行候選 | README 英/繁中、rustdoc、例子、限制、來源與授權、MSRV、changelog、cargo package --list 及解包驗證。不可自動發布。**本機部分完成；repository 網址已填，未發布。** |

**發行阻擋**　任一合法歷史漏報、錯誤時破壞 filter、超界或無界成長、必要證明缺失、未驗證壓縮格式、實際成長仍配置全表、無法解釋的 benchmark 退步。若只能提供較小功能子集，標示實驗版，不能把未完成章節勾掉。C++ 診斷異常本身不阻擋 Rust，但相同合法 trace 在 Rust 必須通過。

**另案**　Linux VM、原生 region locking、contract、payload 與持久化先不進核心。評估 lazy cleanup、成長策略對其他 filter 的適用性前先取得獨立基線。
