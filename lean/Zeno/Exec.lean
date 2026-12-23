import Zeno.Growth
/-! Runs the verified model on operation files so that its physical slots can be
compared with those of the Rust implementation. -/
namespace Zeno

theorem leaves_at {k : Nat} {i : Bits} (h : i.length = k) : (leaves k [])[val i]? = some i := by
  have lt : val i < 2 ^ k := h ▸ val_lt i
  have m := congrArg (·[val i]?) (val_leaves k [])
  simp only [List.getElem?_map, List.getElem?_range lt, Option.map_some] at m
  cases e : (leaves k [])[val i]? with
  | none => rw [e] at m; simp at m
  | some j =>
    rw [e] at m
    obtain ⟨t, ht, rfl⟩ := mem_leaves.mp (List.mem_of_getElem? e)
    simp only [Option.map_some, Option.some.injEq] at m ⊢
    exact val_inj (by omega) (by simpa [val] using m)

/-- Tabulates all runs, so that chains of updates do not pile up. -/
def State.memo (S : State) : State :=
  let runs := ((leaves S.q []).map S.run).toArray
  { S with run := fun i => runs.getD (val i) {} }

/-- Tabulating changes no run. -/
theorem memo_run (S : State) {i : Bits} (h : i.length = S.q) : S.memo.run i = S.run i := by
  simp [State.memo, List.getElem?_map, leaves_at h]

structure Machine where
  w0 : Nat
  r : Nat
  widening : Bool
  w : Nat
  e : Nat := 0
  p : Nat := 0
  n : Nat
  state : State
  /-- Edits since the runs were last tabulated. -/
  age : Nat := 0
  /-- Deletes settle at once, from `S` to the next growth step. -/
  atOnce : Bool := false

def slotsFor (q r e : Nat) : Nat :=
  ((scheduleRows.find? fun x => x.1 == q && x.2.1 == r && x.2.2.1 == e).map (·.2.2.2)).getD 0

namespace Machine
def new (q w r : Nat) (widening : Bool) : Machine :=
  { w0 := w, r, widening, w, n := slotsFor q r 0, state := .empty q (w - 1) }

def grow (m : Machine) : Machine :=
  if m.e + 1 < m.r then
    { m with e := m.e + 1, n := slotsFor m.state.q m.r (m.e + 1), atOnce := false }
  else
    let p := m.p + 1
    let w := if m.widening then m.w0 + 2 * (p + 1).log2 else m.w0
    { m with e := 0, p, w, n := slotsFor (m.state.q + 1) m.r 0,
             state := (m.state.double (w - 1)).memo, age := 0, atOnce := false }

/-- Every run as `canonical first: slots`, preceded by the geometry. -/
def dump (m : Machine) : List String :=
  if h : 2 ≤ m.w then
    let rs := starts 0 (image m.n m.w h m.state)
    s!"P {m.state.q} {m.e} {m.w} {m.n} {m.state.len}" ::
      rs.map fun (s, a, c) => s!"{s} {a}: " ++ " ".intercalate (c.map toString)
  else []

def digest (s : String) : Bits :=
  toBits 64 (s.foldl (fun n c =>
    n * 16 + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)

def update (m : Machine) (s : State) : Machine :=
  if m.age < 32 then { m with state := s, age := m.age + 1 }
  else { m with state := s.memo, age := 0 }

/-- Settles the deferred deletes of `s`. -/
def settle (m : Machine) (s : State) : Machine :=
  { m with state := s.clean.memo, age := 0 }

def step (m : Machine) (line : String) : Machine × List String :=
  match line.splitOn " " with
  | ["I", h] => (m.update (m.state.insert (digest h)), [])
  | ["D", h] => match m.state.remove (digest h) with
    | some s => (if m.atOnce then m.settle s else m.update s, ["D 1"])
    | none => (m, ["D 0"])
  | ["Q", h] => (m, [s!"Q {if m.state.query (digest h) then 1 else 0}"])
  | ["G"] => (m.grow, [])
  | ["S"] => ({ m.settle m.state with atOnce := true }, [])
  | ["P"] => (m, m.dump)
  | _ => (m, [s!"? {line}"])
end Machine
end Zeno
