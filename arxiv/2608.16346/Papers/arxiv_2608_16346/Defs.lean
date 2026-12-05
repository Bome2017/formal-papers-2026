module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Böhler, Simon Daniel, David Richter,
   Pascal Weisenburger, Mira Mezini, "Mechanizing Choreographic Programs and Hoare Logic with
   State Transformers", arXiv:2608.16346, https://arxiv.org/abs/2608.16346. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-!
# State-Transformer Choreographies: Syntax, Projection, Semantics, and Hoare Triples

Core definitions for the state-transformer choreographic language, endpoint projection,
small-step operational semantics (as `Cslib.LTS` labelled transition systems), fuel-based
interpreter, and semantic Hoare triples from *Mechanizing Choreographic Programs and Hoare
Logic with State Transformers* (`arXiv:2608.16346`).

## Main definitions

- `Papers.arxiv_2608_16346.Sig`: Role, local-state, method, procedure, and interpretation
  signature (Section 3.1).
- `Papers.arxiv_2608_16346.Chor`: Intrinsically typed syntax of choreographies (Figure 1).
- `Papers.arxiv_2608_16346.Proc`: Intrinsically typed syntax of endpoint processes (Figure 2).
- `Papers.arxiv_2608_16346.Chor.proj`: Endpoint projection from choreographies to networks
  (Figure 3).
- `Papers.arxiv_2608_16346.Chor.seq`, `Papers.arxiv_2608_16346.Proc.seq`: Sequential
  composition of choreographies and processes (Figures 5 and 7).
- `Papers.arxiv_2608_16346.ChorStep`, `Papers.arxiv_2608_16346.NetStep`: Operational
  semantics of choreographies and networks (Figures 4 and 6), packaged as `chorLTS` and
  `netLTS`.
- `Papers.arxiv_2608_16346.Chor.interp`: Fuel-based deterministic interpreter (Section 3.6).
- `Papers.arxiv_2608_16346.HoareTriple`, `Papers.arxiv_2608_16346.ChorNStep`: Semantic
  partial-correctness Hoare triple and `n`-step relation (Section 3.8).
-/

public section

namespace Papers.arxiv_2608_16346

universe u

/-- A signature specifying participant roles, role-indexed local states and local methods,
procedure identifiers, and the state-transformer interpretation of local methods
(Section 3.1 of `arXiv:2608.16346`). -/
structure Sig : Type (u + 1) where
  /-- The type of participant roles. -/
  Role : Type u
  /-- Roles are inhabited (non-empty). -/
  inhRole : Inhabited Role
  /-- Equality of roles is decidable. -/
  decRole : DecidableEq Role
  /-- Type of local states for each role. -/
  LState : Role → Type u
  /-- Type of local methods available to each role. -/
  Method : Role → Type u
  /-- Type of global procedure identifiers. -/
  Func : Type u
  /-- State-transformer interpretation of each role's local methods. -/
  I : (p : Role) → Method p → LState p → LState p

/-- Global state mapping each role to its local state (Section 3.4). -/
abbrev GState (sig : Sig.{u}) : Type u :=
  (p : sig.Role) → sig.LState p

/-- Update the local state of role `p` in global state `g` to `x`. -/
@[expose]
def GState.update {sig : Sig.{u}} (g : GState sig) (p : sig.Role) (x : sig.LState p) :
    GState sig :=
  @Function.update sig.Role sig.LState sig.decRole g p x

@[simp]
theorem GState.update_self {sig : Sig.{u}} (g : GState sig) (p : sig.Role) (x : sig.LState p) :
    (g.update p x) p = x :=
  @Function.update_self sig.Role sig.LState sig.decRole p x g

@[simp]
theorem GState.update_of_ne {sig : Sig.{u}} {p q : sig.Role} (h : q ≠ p) (g : GState sig)
    (x : sig.LState p) : (g.update p x) q = g q :=
  @Function.update_of_ne sig.Role sig.LState sig.decRole q p h x g

/-- Updating distinct roles in a global state commutes. -/
theorem GState.update_comm {sig : Sig.{u}} {p q : sig.Role} (h : p ≠ q) (g : GState sig)
    (x : sig.LState p) (y : sig.LState q) :
    (g.update p x).update q y = (g.update q y).update p x := by
  funext r
  let _ := sig.decRole
  by_cases hrq : r = q
  · subst hrq
    simp [h.symm]
  · by_cases hrp : r = p
    · subst hrp
      simp [hrq]
    · simp [hrq, hrp]

@[simp]
theorem GState.update_eq_self {sig : Sig.{u}} (g : GState sig) (p : sig.Role) :
    g.update p (g p) = g := by
  funext r
  let _ := sig.decRole
  by_cases h : r = p
  · subst h
    simp
  · simp [h]

@[simp]
theorem GState.update_idem {sig : Sig.{u}} (g : GState sig) (p : sig.Role)
    (x y : sig.LState p) : (g.update p x).update p y = g.update p y := by
  funext r
  let _ := sig.decRole
  by_cases h : r = p
  · subst h
    simp
  · simp [h]

/-- Intrinsically typed syntax of choreographies parametrized by a signature `sig`
(Figure 1, `fig:choreographies`). -/
inductive Chor (sig : Sig.{u}) : Type (u + 1)
  /-- Run local method `eff` on role `p`, then continue with `c`. -/
  | run (p : sig.Role) (eff : sig.Method p) (c : Chor sig)
  /-- Communicate a message of type `m` computed by `v` from role `p` to distinct role `q`,
  updating `q`'s local state via `u`, then continue with `c`. -/
  | com {m : Type u} (p q : sig.Role) (h : p ≠ q)
      (v : sig.LState p → m) (u : sig.LState q → m → sig.LState q) (c : Chor sig)
  /-- Broadcast a value of type `m` computed by `v` from role `p` to all roles,
  branching via continuation `c`. -/
  | bcast {m : Type u} (p : sig.Role) (v : sig.LState p → m) (c : m → Chor sig)
  /-- Synchronously call procedure `x`, then continue with `c`. -/
  | call (x : sig.Func) (c : Chor sig)
  /-- Terminated choreography. -/
  | done

/-- Intrinsically typed syntax of local processes for role `p`
(Figure 2, `fig:processes`). -/
inductive Proc (sig : Sig.{u}) (p : sig.Role) : Type (u + 1)
  /-- Execute local method `e`, then continue with `b`. -/
  | run (e : sig.Method p) (b : Proc sig p)
  /-- Send a message of type `m` computed by `v` to role `q`, then continue with `b`. -/
  | send {m : Type u} (q : sig.Role) (v : sig.LState p → m) (b : Proc sig p)
  /-- Receive a message of type `m` from role `q`, updating local state with `u`,
  then continue with `b`. -/
  | recv {m : Type u} (q : sig.Role) (u : sig.LState p → m → sig.LState p) (b : Proc sig p)
  /-- Broadcast a value of type `m` computed by `v` to all other roles and continue with `b`. -/
  | shout {m : Type u} (v : sig.LState p → m) (b : m → Proc sig p)
  /-- Listen for a broadcast of type `m` from role `q` and continue with `b`. -/
  | listen {m : Type u} (q : sig.Role) (b : m → Proc sig p)
  /-- Call procedure `x`, then continue with `b`. -/
  | call (x : sig.Func) (b : Proc sig p)
  /-- Terminated process. -/
  | done

/-- A network assigns a local process to each role (Section 3.3). -/
abbrev Netw (sig : Sig.{u}) : Type (u + 1) :=
  (p : sig.Role) → Proc sig p

/-- Update the process assigned to role `p` in network `n` to `b`. -/
@[expose]
def Netw.update {sig : Sig.{u}} (n : Netw sig) (p : sig.Role) (b : Proc sig p) : Netw sig :=
  @Function.update sig.Role (Proc sig) sig.decRole n p b

@[simp]
theorem Netw.update_self {sig : Sig.{u}} (n : Netw sig) (p : sig.Role) (b : Proc sig p) :
    (n.update p b) p = b :=
  @Function.update_self sig.Role (Proc sig) sig.decRole p b n

@[simp]
theorem Netw.update_of_ne {sig : Sig.{u}} {p q : sig.Role} (h : q ≠ p) (n : Netw sig)
    (b : Proc sig p) : (n.update p b) q = n q :=
  @Function.update_of_ne sig.Role (Proc sig) sig.decRole q p h b n

/-- Updating distinct roles in a network commutes. -/
theorem Netw.update_comm {sig : Sig.{u}} {p q : sig.Role} (h : p ≠ q) (n : Netw sig)
    (b₁ : Proc sig p) (b₂ : Proc sig q) :
    (n.update p b₁).update q b₂ = (n.update q b₂).update p b₁ := by
  funext r
  let _ := sig.decRole
  by_cases hrq : r = q
  · subst hrq
    simp [h.symm]
  · by_cases hrp : r = p
    · subst hrp
      simp [hrq]
    · simp [hrq, hrp]

@[simp]
theorem Netw.update_eq_self {sig : Sig.{u}} (n : Netw sig) (p : sig.Role) :
    n.update p (n p) = n := by
  funext r
  let _ := sig.decRole
  by_cases h : r = p
  · subst h
    simp
  · simp [h]

@[simp]
theorem Netw.update_idem {sig : Sig.{u}} (n : Netw sig) (p : sig.Role)
    (b₁ b₂ : Proc sig p) : (n.update p b₁).update p b₂ = n.update p b₂ := by
  funext r
  let _ := sig.decRole
  by_cases h : r = p
  · subst h
    simp
  · simp [h]

/-- A procedure environment mapping each procedure identifier to its choreography body
(`𝒟 : Func → Chor`, Section 3.4). -/
abbrev ProcEnv (sig : Sig.{u}) : Type (u + 1) :=
  sig.Func → Chor sig

/-- Sequential composition of choreographies (Figure 5, `fig:seq`). -/
@[expose]
def Chor.seq {sig : Sig.{u}} : Chor sig → Chor sig → Chor sig
  | .run p e c, c' => .run p e (c.seq c')
  | .com p q h v u c, c' => .com p q h v u (c.seq c')
  | .bcast p v c, c' => .bcast p v (fun m ↦ (c m).seq c')
  | .call f c, c' => .call f (c.seq c')
  | .done, c' => c'

@[simp]
theorem Chor.seq_run {sig : Sig.{u}} (p : sig.Role) (e : sig.Method p) (c c' : Chor sig) :
    (Chor.run p e c).seq c' = .run p e (c.seq c') := rfl

@[simp]
theorem Chor.seq_com {sig : Sig.{u}} {m : Type u} (p q : sig.Role) (h : p ≠ q)
    (v : sig.LState p → m) (u : sig.LState q → m → sig.LState q) (c c' : Chor sig) :
    (Chor.com p q h v u c).seq c' = .com p q h v u (c.seq c') := rfl

@[simp]
theorem Chor.seq_bcast {sig : Sig.{u}} {m : Type u} (p : sig.Role)
    (v : sig.LState p → m) (c : m → Chor sig) (c' : Chor sig) :
    (Chor.bcast p v c).seq c' = .bcast p v (fun x ↦ (c x).seq c') := rfl

@[simp]
theorem Chor.seq_call {sig : Sig.{u}} (f : sig.Func) (c c' : Chor sig) :
    (Chor.call f c).seq c' = .call f (c.seq c') := rfl

@[simp]
theorem Chor.seq_done_left {sig : Sig.{u}} (c' : Chor sig) :
    (Chor.done : Chor sig).seq c' = c' := rfl

/-- Sequential composition of local processes (Figure 7, `fig:seqp`). -/
@[expose]
def Proc.seq {sig : Sig.{u}} {p : sig.Role} : Proc sig p → Proc sig p → Proc sig p
  | .send q v b, b' => .send q v (b.seq b')
  | .recv q u b, b' => .recv q u (b.seq b')
  | .listen q b, b' => .listen q (fun m ↦ (b m).seq b')
  | .shout v b, b' => .shout v (fun m ↦ (b m).seq b')
  | .run e b, b' => .run e (b.seq b')
  | .call f b, b' => .call f (b.seq b')
  | .done, b' => b'

@[simp]
theorem Proc.seq_send {sig : Sig.{u}} {p : sig.Role} {m : Type u} (q : sig.Role)
    (v : sig.LState p → m) (b b' : Proc sig p) :
    (Proc.send q v b).seq b' = .send q v (b.seq b') := rfl

@[simp]
theorem Proc.seq_recv {sig : Sig.{u}} {p : sig.Role} {m : Type u} (q : sig.Role)
    (u : sig.LState p → m → sig.LState p) (b b' : Proc sig p) :
    (Proc.recv q u b).seq b' = .recv q u (b.seq b') := rfl

@[simp]
theorem Proc.seq_listen {sig : Sig.{u}} {p : sig.Role} {m : Type u} (q : sig.Role)
    (b : m → Proc sig p) (b' : Proc sig p) :
    (Proc.listen q b).seq b' = .listen q (fun x ↦ (b x).seq b') := rfl

@[simp]
theorem Proc.seq_shout {sig : Sig.{u}} {p : sig.Role} {m : Type u}
    (v : sig.LState p → m) (b : m → Proc sig p) (b' : Proc sig p) :
    (Proc.shout v b).seq b' = .shout v (fun x ↦ (b x).seq b') := rfl

@[simp]
theorem Proc.seq_run {sig : Sig.{u}} {p : sig.Role} (e : sig.Method p) (b b' : Proc sig p) :
    (Proc.run e b).seq b' = .run e (b.seq b') := rfl

@[simp]
theorem Proc.seq_call {sig : Sig.{u}} {p : sig.Role} (f : sig.Func) (b b' : Proc sig p) :
    (Proc.call f b).seq b' = .call f (b.seq b') := rfl

@[simp]
theorem Proc.seq_done_left {sig : Sig.{u}} {p : sig.Role} (b' : Proc sig p) :
    (Proc.done : Proc sig p).seq b' = b' := rfl

/-- Endpoint projection mapping a choreography to a network of processes
(Figure 3, `fig:formepp`). -/
@[expose]
def Chor.proj {sig : Sig.{u}} (c : Chor sig) : Netw sig :=
  fun r ↦
    let _ := sig.decRole
    match c with
    | .run p e c' =>
      if h : r = p then .run (h ▸ e) (c'.proj r) else c'.proj r
    | .com p q _ v u c' =>
      if h₁ : r = p then .send q (h₁ ▸ v) (c'.proj r)
      else if h₂ : r = q then .recv p (h₂ ▸ u) (c'.proj r)
      else c'.proj r
    | .bcast p v c' =>
      if h : r = p then .shout (h ▸ v) (fun m ↦ (c' m).proj r)
      else .listen p (fun m ↦ (c' m).proj r)
    | .call f c' => .call f (c'.proj r)
    | .done => .done

@[simp]
theorem Chor.proj_run_self {sig : Sig.{u}} (p : sig.Role) (e : sig.Method p) (c : Chor sig) :
    (Chor.run p e c).proj p = .run e (c.proj p) := by
  let _ := sig.decRole
  simp [Chor.proj]

@[simp]
theorem Chor.proj_run_ne {sig : Sig.{u}} {p r : sig.Role} (h : r ≠ p) (e : sig.Method p)
    (c : Chor sig) : (Chor.run p e c).proj r = c.proj r := by
  let _ := sig.decRole
  simp [Chor.proj, h]

@[simp]
theorem Chor.proj_com_sender {sig : Sig.{u}} {m : Type u} (p q : sig.Role) (hpq : p ≠ q)
    (v : sig.LState p → m) (u : sig.LState q → m → sig.LState q) (c : Chor sig) :
    (Chor.com p q hpq v u c).proj p = .send q v (c.proj p) := by
  let _ := sig.decRole
  simp [Chor.proj]

@[simp]
theorem Chor.proj_com_receiver {sig : Sig.{u}} {m : Type u} (p q : sig.Role) (hpq : p ≠ q)
    (v : sig.LState p → m) (u : sig.LState q → m → sig.LState q) (c : Chor sig) :
    (Chor.com p q hpq v u c).proj q = .recv p u (c.proj q) := by
  let _ := sig.decRole
  simp [Chor.proj, hpq.symm]

@[simp]
theorem Chor.proj_com_other {sig : Sig.{u}} {m : Type u} {p q r : sig.Role} (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) (v : sig.LState p → m)
    (u : sig.LState q → m → sig.LState q) (c : Chor sig) :
    (Chor.com p q hpq v u c).proj r = c.proj r := by
  let _ := sig.decRole
  simp [Chor.proj, hrp, hrq]

@[simp]
theorem Chor.proj_bcast_self {sig : Sig.{u}} {m : Type u} (p : sig.Role)
    (v : sig.LState p → m) (c : m → Chor sig) :
    (Chor.bcast p v c).proj p = .shout v (fun x ↦ (c x).proj p) := by
  let _ := sig.decRole
  simp [Chor.proj]

@[simp]
theorem Chor.proj_bcast_ne {sig : Sig.{u}} {m : Type u} {p r : sig.Role} (h : r ≠ p)
    (v : sig.LState p → m) (c : m → Chor sig) :
    (Chor.bcast p v c).proj r = .listen p (fun x ↦ (c x).proj r) := by
  let _ := sig.decRole
  simp [Chor.proj, h]

@[simp]
theorem Chor.proj_call {sig : Sig.{u}} (f : sig.Func) (c : Chor sig) (r : sig.Role) :
    (Chor.call f c).proj r = .call f (c.proj r) := rfl

@[simp]
theorem Chor.proj_done {sig : Sig.{u}} (r : sig.Role) :
    (Chor.done : Chor sig).proj r = .done := rfl

/-- Transition labels shared by the choreography and network labelled transition systems
(Section 3.4). -/
inductive Label (sig : Sig.{u}) : Type u
  /-- Local method execution at role `p`. -/
  | run (p : sig.Role)
  /-- Point-to-point communication from `p` to `q`. -/
  | com (p q : sig.Role)
  /-- Broadcast initiated by role `p`. -/
  | bcast (p : sig.Role)
  /-- Synchronous procedure call. -/
  | call

/-- Disjointness predicate on transition labels: two labels are disjoint iff both are local
method executions or point-to-point communications involving disjoint sets of roles
(Section 3.4). -/
def Label.disjoint {sig : Sig.{u}} : Label sig → Label sig → Prop
  | .run p, .run q => p ≠ q
  | .com p q, .run r => p ≠ r ∧ q ≠ r
  | .run r, .com p q => r ≠ p ∧ r ≠ q
  | .com p q, .com r s => p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s
  | _, _ => False

@[simp]
theorem Label.disjoint_run_run {sig : Sig.{u}} (p q : sig.Role) :
    (Label.run p).disjoint (.run q) ↔ p ≠ q := Iff.rfl

/-- Characterization of `Label.disjoint` for a communication and a local run. -/
theorem Label.disjoint_com_run_iff {sig : Sig.{u}} (p q r : sig.Role) :
    (Label.com p q).disjoint (.run r) ↔ p ≠ r ∧ q ≠ r := Iff.rfl

/-- Characterization of `Label.disjoint` for a local run and a communication. -/
theorem Label.disjoint_run_com_iff {sig : Sig.{u}} (r p q : sig.Role) :
    (Label.run r).disjoint (.com p q) ↔ r ≠ p ∧ r ≠ q := Iff.rfl

/-- Characterization of `Label.disjoint` for two communications. -/
theorem Label.disjoint_com_com_iff {sig : Sig.{u}} (p q r s : sig.Role) :
    (Label.com p q).disjoint (.com r s) ↔ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := Iff.rfl

@[simp]
theorem Label.not_disjoint_bcast_left {sig : Sig.{u}} (p : sig.Role) (l : Label sig) :
    ¬ (Label.bcast p).disjoint l := by
  cases l <;> simp [Label.disjoint]

@[simp]
theorem Label.not_disjoint_bcast_right {sig : Sig.{u}} (l : Label sig) (p : sig.Role) :
    ¬ l.disjoint (.bcast p) := by
  cases l <;> simp [Label.disjoint]

@[simp]
theorem Label.not_disjoint_call_left {sig : Sig.{u}} (l : Label sig) :
    ¬ Label.call.disjoint l := by
  cases l <;> simp [Label.disjoint]

@[simp]
theorem Label.not_disjoint_call_right {sig : Sig.{u}} (l : Label sig) :
    ¬ l.disjoint Label.call := by
  cases l <;> simp [Label.disjoint]

/-- Label disjointness is symmetric. -/
theorem Label.disjoint_symm {sig : Sig.{u}} {l₁ l₂ : Label sig}
    (h : l₁.disjoint l₂) : l₂.disjoint l₁ := by
  cases l₁ <;> cases l₂ <;> simp only [Label.disjoint] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Label disjointness is irreflexive. -/
theorem Label.not_disjoint_self {sig : Sig.{u}} (l : Label sig) : ¬ l.disjoint l := by
  cases l <;> simp [Label.disjoint]

/-- Disjoint labels are distinct. -/
theorem Label.ne_of_disjoint {sig : Sig.{u}} {l₁ l₂ : Label sig}
    (h : l₁.disjoint l₂) : l₁ ≠ l₂ := by
  intro heq
  subst heq
  exact Label.not_disjoint_self l₁ h

/-- Disjointness from a communication label implies disjointness from its sender's run label. -/
theorem Label.disjoint_run_left_of_com {sig : Sig.{u}} {p q : sig.Role} {l : Label sig}
    (h : (Label.com p q).disjoint l) : (Label.run p).disjoint l := by
  cases l with
  | run r => exact h.1
  | com r s => exact ⟨h.1, h.2.1⟩
  | bcast _ => exact False.elim h
  | call => exact False.elim h

/-- Disjointness from a communication label implies disjointness from its receiver's run label. -/
theorem Label.disjoint_run_right_of_com {sig : Sig.{u}} {p q : sig.Role} {l : Label sig}
    (h : (Label.com p q).disjoint l) : (Label.run q).disjoint l := by
  cases l with
  | run r => exact h.2
  | com r s => exact ⟨h.2.2.1, h.2.2.2⟩
  | bcast _ => exact False.elim h
  | call => exact False.elim h

/-- Small-step operational semantics of choreographies (Figure 4, `fig:sem-choreographies`). -/
inductive ChorStep {sig : Sig.{u}} (d : ProcEnv sig) :
    Chor sig → GState sig → Label sig → Chor sig → GState sig → Prop
  /-- Execute a local method at role `p` (`Crun`). -/
  | crun {p : sig.Role} {e : sig.Method p} {c : Chor sig} {g g' : GState sig}
      (hg : g' = g.update p (sig.I p e (g p))) :
      ChorStep d (.run p e c) g (.run p) c g'
  /-- Execute a point-to-point communication from `p` to `q` (`Ccom`). -/
  | ccom {m : Type u} {p q : sig.Role} {hpq : p ≠ q}
      {v : sig.LState p → m} {u : sig.LState q → m → sig.LState q}
      {c : Chor sig} {g g' : GState sig}
      (hg : g' = g.update q (u (g q) (v (g p)))) :
      ChorStep d (.com p q hpq v u c) g (.com p q) c g'
  /-- Delay a local method at `p` to execute a disjoint step in `c` (`CdelayRun`). -/
  | cdelayRun {p : sig.Role} {e : sig.Method p} {c c' : Chor sig}
      {g g' : GState sig} {l : Label sig}
      (hdisj : (Label.run p).disjoint l) (hstep : ChorStep d c g l c' g') :
      ChorStep d (.run p e c) g l (.run p e c') g'
  /-- Delay a communication between `p` and `q` to execute a disjoint step in `c` (`CdelayCom`). -/
  | cdelayCom {m : Type u} {p q : sig.Role} {hpq : p ≠ q}
      {v : sig.LState p → m} {u : sig.LState q → m → sig.LState q}
      {c c' : Chor sig} {g g' : GState sig} {l : Label sig}
      (hdisj : (Label.com p q).disjoint l) (hstep : ChorStep d c g l c' g') :
      ChorStep d (.com p q hpq v u c) g l (.com p q hpq v u c') g'
  /-- Execute a broadcast initiated by role `p` (`Cbcast`). -/
  | cbcast {m : Type u} {p : sig.Role} {v : sig.LState p → m}
      {c : m → Chor sig} {g : GState sig} :
      ChorStep d (.bcast p v c) g (.bcast p) (c (v (g p))) g
  /-- Synchronously unfold a procedure call (`Ccall`). -/
  | ccall {f : sig.Func} {c : Chor sig} {g : GState sig} :
      ChorStep d (.call f c) g .call ((d f).seq c) g

/-- The terminated choreography `.done` cannot take any step. -/
theorem ChorStep.not_done {sig : Sig.{u}} {d : ProcEnv sig} {g g' : GState sig}
    {l : Label sig} {c' : Chor sig} (h : ChorStep d .done g l c' g') : False := by
  cases h

/-- Small-step operational semantics of networks (Figure 6, `fig:sem-networks`). -/
inductive NetStep {sig : Sig.{u}} (d : ProcEnv sig) :
    Netw sig → GState sig → Label sig → Netw sig → GState sig → Prop
  /-- Execute a local method on role `p` (`Nrun`). -/
  | nrun {p : sig.Role} {e : sig.Method p} {b : Proc sig p}
      {n m : Netw sig} {g g' : GState sig}
      (hg : g' = g.update p (sig.I p e (g p)))
      (hn : n p = .run e b)
      (hm : m = n.update p b) :
      NetStep d n g (.run p) m g'
  /-- Synchronously enter procedure `f` across all roles (`Ncall`). -/
  | ncall {f : sig.Func} {b : Netw sig} {n m : Netw sig} {g : GState sig}
      (hn : ∀ p, n p = .call f (b p))
      (hm : ∀ p, m p = ((d f).proj p).seq (b p)) :
      NetStep d n g .call m g
  /-- Synchronously communicate from sender `p` to receiver `q` (`Ncom`). -/
  | ncom {ty : Type u} {p q : sig.Role}
      {v : sig.LState p → ty} {u : sig.LState q → ty → sig.LState q}
      {b : Proc sig p} {c : Proc sig q}
      {n m : Netw sig} {g g' : GState sig}
      (hnp : n p = .send q v b)
      (hnq : n q = .recv p u c)
      (hm : m = (n.update p b).update q c)
      (hg : g' = g.update q (u (g q) (v (g p)))) :
      NetStep d n g (.com p q) m g'
  /-- Synchronously broadcast from `p` to all other listening roles (`Nbcast`). -/
  | nbcast {ty : Type u} {p : sig.Role}
      {v : sig.LState p → ty} {b : ty → Proc sig p}
      {n m : Netw sig} {g : GState sig}
      (hnp : n p = .shout v b)
      (f : (q : sig.Role) → (q ≠ p) → { b' : ty → Proc sig q // n q = .listen p b' })
      (hmp : m p = b (v (g p)))
      (hmq : ∀ q (h : q ≠ p), m q = (f q h).1 (v (g p))) :
      NetStep d n g (.bcast p) m g

/-- Package the choreography operational semantics as a `Cslib.LTS`. -/
@[expose, simps]
def chorLTS {sig : Sig.{u}} (d : ProcEnv sig) :
    Cslib.LTS (Chor sig × GState sig) (Label sig) where
  Tr x l y := ChorStep d x.1 x.2 l y.1 y.2

/-- Package the network operational semantics as a `Cslib.LTS`. -/
@[expose, simps]
def netLTS {sig : Sig.{u}} (d : ProcEnv sig) :
    Cslib.LTS (Netw sig × GState sig) (Label sig) where
  Tr x l y := NetStep d x.1 x.2 l y.1 y.2

/-- Characterization of the unlabelled choreography transition relation. -/
theorem chorLTS_unlabelledTr_iff {sig : Sig.{u}} (d : ProcEnv sig)
    (c c' : Chor sig) (g g' : GState sig) :
    (chorLTS d).UnlabelledTr (c, g) (c', g') ↔ ∃ l, ChorStep d c g l c' g' := Iff.rfl

/-- Characterization of the unlabelled network transition relation. -/
theorem netLTS_unlabelledTr_iff {sig : Sig.{u}} (d : ProcEnv sig)
    (n n' : Netw sig) (g g' : GState sig) :
    (netLTS d).UnlabelledTr (n, g) (n', g') ↔ ∃ l, NetStep d n g l n' g' := Iff.rfl

/-- Reflexive-transitive closure of the choreography operational semantics (`→⋆`). -/
abbrev ChorStepStar {sig : Sig.{u}} (d : ProcEnv sig) (c : Chor sig) (g : GState sig)
    (c' : Chor sig) (g' : GState sig) : Prop :=
  Relation.ReflTransGen (chorLTS d).UnlabelledTr (c, g) (c', g')

/-- Prepend a single choreography step to a multi-step choreography reduction. -/
theorem ChorStepStar.head {sig : Sig.{u}} {d : ProcEnv sig} {c c' c'' : Chor sig}
    {g g' g'' : GState sig} {l : Label sig}
    (h₁ : ChorStep d c g l c' g') (h₂ : ChorStepStar d c' g' c'' g'') :
    ChorStepStar d c g c'' g'' :=
  Relation.ReflTransGen.head (b := (c', g')) ⟨l, h₁⟩ h₂

/-- Lift a single choreography step to a multi-step choreography reduction. -/
theorem ChorStepStar.single {sig : Sig.{u}} {d : ProcEnv sig} {c c' : Chor sig}
    {g g' : GState sig} {l : Label sig} (h : ChorStep d c g l c' g') :
    ChorStepStar d c g c' g' :=
  Relation.ReflTransGen.single ⟨l, h⟩

/-- Reflexive-transitive closure of the network operational semantics (`⇝⋆`). -/
abbrev NetStepStar {sig : Sig.{u}} (d : ProcEnv sig) (n : Netw sig) (g : GState sig)
    (n' : Netw sig) (g' : GState sig) : Prop :=
  Relation.ReflTransGen (netLTS d).UnlabelledTr (n, g) (n', g')

/-- The `n`-step choreography reduction relation `⟨c | g⟩ ↠ⁿ ⟨c' | g'⟩`
(Section 3.8, Definition of N-Step Relation), instantiated via `Relation.RelatesInSteps`. -/
abbrev ChorNStep {sig : Sig.{u}} (d : ProcEnv sig) (n : ℕ) (c : Chor sig) (g : GState sig)
    (c' : Chor sig) (g' : GState sig) : Prop :=
  Relation.RelatesInSteps (chorLTS d).UnlabelledTr (c, g) (c', g') n

/-- Zero-step constructor of `ChorNStep` (Section 3.8). -/
theorem ChorNStep.zero {sig : Sig.{u}} {d : ProcEnv sig} (c : Chor sig) (g : GState sig) :
    ChorNStep d 0 c g c g :=
  Relation.RelatesInSteps.refl (c, g)

/-- Inductive head-step constructor of `ChorNStep` (Section 3.8). -/
theorem ChorNStep.step {sig : Sig.{u}} {d : ProcEnv sig} {n : ℕ}
    {c c' c'' : Chor sig} {g g' g'' : GState sig} {l : Label sig}
    (h₁ : ChorStep d c g l c' g') (h₂ : ChorNStep d n c' g' c'' g'') :
    ChorNStep d (n + 1) c g c'' g'' :=
  Relation.RelatesInSteps.head (c, g) (c', g') (c'', g'') n ⟨l, h₁⟩ h₂

/-- Map an `n`-step choreography reduction to the reflexive-transitive closure `ChorStepStar`. -/
theorem ChorNStep.to_star {sig : Sig.{u}} {d : ProcEnv sig} {n : ℕ}
    {c c' : Chor sig} {g g' : GState sig} (h : ChorNStep d n c g c' g') :
    ChorStepStar d c g c' g' :=
  h.reflTransGen

/-- Every `ChorStepStar` derivation has a finite step length `n`. -/
theorem ChorStepStar.exists_nstep {sig : Sig.{u}} {d : ProcEnv sig}
    {c c' : Chor sig} {g g' : GState sig} (h : ChorStepStar d c g c' g') :
    ∃ n, ChorNStep d n c g c' g' :=
  h.relatesInSteps

/-- Every `ChorStepStar` starting from `.done` leaves the choreography and state unchanged. -/
theorem ChorStepStar.done_eq {sig : Sig.{u}} {d : ProcEnv sig}
    {c' : Chor sig} {g g' : GState sig} (h : ChorStepStar d .done g c' g') :
    c' = .done ∧ g' = g := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨rfl, rfl⟩
  | head hstep _ =>
    rcases hstep with ⟨_, h⟩
    exact False.elim h.not_done

/-- The configuration `(.done, g)` is terminal in `chorLTS d`. -/
theorem chorLTS_isTerminal_done {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig) :
    (chorLTS d).IsTerminal (.done, g) :=
  fun _ _ h ↦ h.not_done

/-- Fuel-based deterministic interpreter for choreographies (Section 3.6, `sec:interp`). -/
@[expose]
def Chor.interp {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig) :
    Chor sig → ℕ → Option (GState sig)
  | .run p e c, n + 1 => c.interp d (g.update p (sig.I p e (g p))) n
  | .com p q _ v u c, n + 1 => c.interp d (g.update q (u (g q) (v (g p)))) n
  | .bcast p v c, n + 1 => (c (v (g p))).interp d g n
  | .call x c, n + 1 => (d x).interp d g n >>= (c.interp d · n)
  | .done, _ + 1 => some g
  | _, 0 => none

@[simp]
theorem Chor.interp_zero {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig) (c : Chor sig) :
    c.interp d g 0 = none := by
  cases c <;> rfl

@[simp]
theorem Chor.interp_done_succ {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig) (n : ℕ) :
    (Chor.done : Chor sig).interp d g (n + 1) = some g := rfl

@[simp]
theorem Chor.interp_run_succ {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig)
    (p : sig.Role) (e : sig.Method p) (c : Chor sig) (n : ℕ) :
    (Chor.run p e c).interp d g (n + 1) = c.interp d (g.update p (sig.I p e (g p))) n := rfl

@[simp]
theorem Chor.interp_com_succ {sig : Sig.{u}} {m : Type u} (d : ProcEnv sig) (g : GState sig)
    (p q : sig.Role) (h : p ≠ q) (v : sig.LState p → m)
    (u : sig.LState q → m → sig.LState q) (c : Chor sig) (n : ℕ) :
    (Chor.com p q h v u c).interp d g (n + 1) =
      c.interp d (g.update q (u (g q) (v (g p)))) n := rfl

@[simp]
theorem Chor.interp_bcast_succ {sig : Sig.{u}} {m : Type u} (d : ProcEnv sig) (g : GState sig)
    (p : sig.Role) (v : sig.LState p → m) (c : m → Chor sig) (n : ℕ) :
    (Chor.bcast p v c).interp d g (n + 1) = (c (v (g p))).interp d g n := rfl

@[simp]
theorem Chor.interp_call_succ {sig : Sig.{u}} (d : ProcEnv sig) (g : GState sig)
    (x : sig.Func) (c : Chor sig) (n : ℕ) :
    (Chor.call x c).interp d g (n + 1) = ((d x).interp d g n >>= (c.interp d · n)) := rfl

/-- Semantic partial-correctness Hoare triple `⊢_d {P} c {Q}`
(Section 3.8, Definition `def:triple`). -/
def HoareTriple {sig : Sig.{u}} (d : ProcEnv sig) (P : GState sig → Prop) (c : Chor sig)
    (Q : GState sig → Prop) : Prop :=
  ∀ g g', P g → ChorStepStar d c g .done g' → Q g'

/-- Characterization of semantic Hoare triples. -/
theorem hoareTriple_iff {sig : Sig.{u}} {d : ProcEnv sig} {P Q : GState sig → Prop}
    {c : Chor sig} :
    HoareTriple d P c Q ↔ ∀ g g', P g → ChorStepStar d c g .done g' → Q g' := Iff.rfl

end Papers.arxiv_2608_16346
