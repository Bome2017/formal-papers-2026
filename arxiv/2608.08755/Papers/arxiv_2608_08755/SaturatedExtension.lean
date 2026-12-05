module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, "A Lindström Theorem for
   Fitting's Modal Logic over a Finite Heyting Algebra", arXiv:2608.08755,
   https://arxiv.org/abs/2608.08755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08755.AbstractExtension

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Unravellings, Directed Elementary Chains, and Saturated Elementary Extensions

This module formalizes Section 4 (`sec:saturated`) of Litan Kumar Das, *"A Lindström Theorem for
Fitting's Modal Logic over a Finite Heyting Algebra"* (`arXiv:2608.08755`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_08755.PathTo`, `UnravellingWorld`, `unravelling`: the tree unravelling
  `M_w` of a pointed crisp `L`-valued Kripke model `(M, w)`.
* `Papers.arxiv_2608_08755.RelIter`: `n`-step accessibility `R^n` in a Kripke model.
* `Papers.arxiv_2608_08755.KripkeChain`, `KripkeChain.union`: countable chains of Kripke-model
  embeddings and their direct-limit union.

## Main results

* `Papers.arxiv_2608_08755.unravelling_bisimilar` (`main.tex:853`): the endpoint map
  `π : M_w → M` is a bisimulation.
* `Papers.arxiv_2608_08755.realization_extension` (`prop:realization`): every unravelling
  `U = M_w` admits an `L_ext`-elementary embedding into an unravelled model realizing all
  `L_ext`-successor types at states of `U`.
* `Papers.arxiv_2608_08755.saturated_elementary_extension` (`prop:saturated`): under
  compactness, Tarski Union Property, and strong bisimulation invariance, every unravelling
  `M_w` admits an `L_ext`-elementary `L_ext`-saturated extension.
-/

public section

namespace Papers.arxiv_2608_08755

universe u v w

/-! ### Unravelling of a pointed Kripke model (`main.tex:849-853`) -/

/-- A finite `R`-path in a Kripke model `M` starting at `w` and ending at `x`. -/
inductive PathTo {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ) (w : M.W) :
    M.W → Type w where
  /-- The trivial length-0 path `(w)` at the root `w`. -/
  | nil : PathTo M w w
  /-- One-step extension of a path ending at `x` along an edge `x R y`. -/
  | cons {x y : M.W} : PathTo M w x → M.R x y → PathTo M w y

/-- Worlds of the unravelling `M_w`: pairs `⟨x, p⟩` consisting of an endpoint `x` and a finite
`R`-path `p` from `w` to `x`. -/
abbrev UnravellingWorld {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (w : M.W) : Type w :=
  Σ x : M.W, PathTo M w x

/-- The root path `(w)` of the unravelling `M_w`. -/
@[expose]
def unravellingRoot {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (w : M.W) : UnravellingWorld M w :=
  ⟨w, .nil⟩

/-- One-step extension of a node `s` in `M_w` along an `M.R`-edge from its endpoint. -/
@[expose]
def unravellingExtend {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ} {w : M.W}
    (s : UnravellingWorld M w) {y : M.W} (h : M.R s.1 y) : UnravellingWorld M w :=
  ⟨y, .cons s.2 h⟩

/-- Depth (number of edges) of a finite path `p`. -/
def pathDepth {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ} {w : M.W} :
    {x : M.W} → PathTo M w x → ℕ
  | _, .nil => 0
  | _, .cons p _ => pathDepth p + 1

/-- Depth of a node in the unravelling `M_w`. -/
def unravellingDepth {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ} {w : M.W}
    (s : UnravellingWorld M w) : ℕ :=
  pathDepth s.2

@[simp]
theorem unravellingDepth_root {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (w : M.W) :
    unravellingDepth (unravellingRoot M w) = 0 := by
  rfl

@[simp]
theorem unravellingDepth_extend {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {w : M.W}
    (s : UnravellingWorld M w) {y : M.W} (h : M.R s.1 y) :
    unravellingDepth (unravellingExtend s h) = unravellingDepth s + 1 := by
  rfl

/-- One-step extension relation on the unravelling `M_w`. -/
def unravellingRel {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (w : M.W)
    (s t : UnravellingWorld M w) : Prop :=
  match t with
  | ⟨_, .nil⟩ => False
  | ⟨_, .cons p _⟩ => s = ⟨_, p⟩

/-- The tree unravelling `M_w` of a pointed Kripke model `(M, w)` (`main.tex:849-853`). -/
@[expose]
def unravelling {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (w : M.W) : KripkeModel.{u, v, w} L τ where
  W := UnravellingWorld M w
  nonempty := ⟨unravellingRoot M w⟩
  R := unravellingRel M w
  V p s := M.V p s.1

section UnravellingAPI

variable {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ} {w : M.W}

/-- Extending a node `s` along `h : M.R s.1 y` yields an `R`-successor in `unravelling M w`. -/
theorem unravelling_rel_extend (s : UnravellingWorld M w) {y : M.W} (h : M.R s.1 y) :
    (unravelling M w).R s (unravellingExtend s h) := by
  rfl

/-- Every non-root node in `unravelling M w` has a unique immediate predecessor. -/
theorem unravelling_unique_pred {s₁ s₂ t : UnravellingWorld M w}
    (h₁ : (unravelling M w).R s₁ t) (h₂ : (unravelling M w).R s₂ t) : s₁ = s₂ := by
  rcases t with ⟨y, p⟩
  cases p with
  | nil => exact False.elim h₁
  | cons q hq =>
    change s₁ = ⟨_, q⟩ at h₁
    change s₂ = ⟨_, q⟩ at h₂
    exact h₁.trans h₂.symm

/-- Every edge in `unravelling M w` increases depth by `1`. -/
theorem unravelling_rel_depth {s t : UnravellingWorld M w}
    (h : (unravelling M w).R s t) : unravellingDepth t = unravellingDepth s + 1 := by
  rcases t with ⟨y, p⟩
  cases p with
  | nil => exact False.elim h
  | cons q hq =>
    change s = ⟨_, q⟩ at h
    subst h
    rfl

/-- The endpoint map `π(s) = s.1` defines a bisimulation between `unravelling M w` and `M`
(`main.tex:853`). -/
theorem endpoint_isBisimulation (M : KripkeModel.{u, v, w} L τ) (w : M.W) :
    IsBisimulation (unravelling M w) M (fun s x ↦ s.1 = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s x hsx p
    exact hsx ▸ rfl
  · intro s t x hsx hst
    rcases t with ⟨y, p⟩
    cases p with
    | nil => exact False.elim hst
    | cons q hq =>
      change s = ⟨_, q⟩ at hst
      subst hst
      exact ⟨y, hsx ▸ hq, rfl⟩
  · intro s x y hsx hxy
    have hsy : M.R s.1 y := hsx.symm ▸ hxy
    exact ⟨unravellingExtend s hsy, unravelling_rel_extend s hsy, rfl⟩

/-- Every node `s` in `unravelling M w` is bisimilar to its endpoint `s.1` in `M`. -/
theorem unravelling_bisimilar (M : KripkeModel.{u, v, w} L τ) (w : M.W)
    (s : UnravellingWorld M w) : Bisimilar (unravelling M w) s M s.1 :=
  Bisimilar.of_isBisimulation (endpoint_isBisimulation M w) rfl

/-- The root of `unravelling M w` is bisimilar to `(M, w)`. -/
theorem unravelling_root_bisimilar (M : KripkeModel.{u, v, w} L τ) (w : M.W) :
    Bisimilar (unravelling M w) (unravellingRoot M w) M w :=
  unravelling_bisimilar M w (unravellingRoot M w)

end UnravellingAPI

/-! ### Iterated accessibility and iterated modalities `□^n`, `◊₁^n` -/

section IteratedModality

/-- `n`-step accessibility `x R^n y` in a Kripke model `M`. -/
def RelIter {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ) :
    ℕ → M.W → M.W → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z : M.W, M.R x z ∧ RelIter M n z y

/-- Appending one `R`-step to an `n`-step path yields an `(n + 1)`-step path. -/
theorem RelIter.snoc {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ}
    {n : ℕ} {x y z : M.W} (h : RelIter M n x y) (hyz : M.R y z) :
    RelIter M (n + 1) x z := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst h
    exact ⟨z, hyz, rfl⟩
  | succ k ih =>
    rcases h with ⟨u, hxu, huy⟩
    exact ⟨u, hxu, ih huy⟩

/-- `n`-step accessibility is unchanged by taking a signature reduct. -/
theorem relIter_reduct {L : Type u} {τ τ' : Type v}
    (M : KripkeModel.{u, v, w} L τ') (ι : τ → τ') (n : ℕ) (x y : M.W) :
    RelIter (M.reduct ι) n x y ↔ RelIter M n x y := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · rintro ⟨z, hxz, hzy⟩
      exact ⟨z, hxz, (ih z).mp hzy⟩
    · rintro ⟨z, hxz, hzy⟩
      exact ⟨z, hxz, (ih z).mpr hzy⟩

/-- Every finite path `p : PathTo M w x` witnesses `RelIter M (pathDepth p) w x`. -/
theorem pathTo_relIter {L : Type u} {τ : Type v} {M : KripkeModel.{u, v, w} L τ} {w x : M.W}
    (p : PathTo M w x) : RelIter M (pathDepth p) w x := by
  induction p with
  | nil => rfl
  | cons q hq ih => exact ih.snoc hq

/-- An `n`-step path in `unravelling M w` increases depth by exactly `n`. -/
theorem unravelling_relIter_depth {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {w : M.W}
    {n : ℕ} {s t : UnravellingWorld M w} (h : RelIter (unravelling M w) n s t) :
    unravellingDepth t = unravellingDepth s + n := by
  induction n generalizing s with
  | zero =>
    change s = t at h
    subst h
    simp
  | succ k ih =>
    rcases h with ⟨u, hsu, hut⟩
    rw [ih hut, unravelling_rel_depth hsu]
    omega

/-- Every node `s` in `unravelling M w` is reachable from the root in `unravellingDepth s`
steps. -/
theorem unravelling_relIter_root {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {w : M.W} (s : UnravellingWorld M w) :
    RelIter (unravelling M w) (unravellingDepth s) (unravellingRoot M w) s := by
  rcases s with ⟨x, p⟩
  induction p with
  | nil => rfl
  | cons q hq ih =>
    exact ih.snoc (unravelling_rel_extend ⟨_, q⟩ hq)

/-- Reachability from the root in `unravelling M w` in `n` steps characterizes depth `n`. -/
theorem unravelling_relIter_root_iff {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {w : M.W} {n : ℕ} {s : UnravellingWorld M w} :
    RelIter (unravelling M w) n (unravellingRoot M w) s ↔ unravellingDepth s = n := by
  constructor
  · intro h
    have hd := unravelling_relIter_depth h
    simpa only [unravellingDepth_root, Nat.zero_add] using hd
  · rintro rfl
    exact unravelling_relIter_root s

/-- Satisfaction of `□^n φ` at `(M, x)` iff `φ` holds at all `n`-step successors of `x`. -/
theorem models_boxIter_iff {L : Type u} [HeytingAlgebra L] [Finite L]
    (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M : KripkeModel.{u, u, u} L τ) (n : ℕ) (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M (L_ext.boxIter n φ) x ↔
      ∀ y : M.W, RelIter M n x y → L_ext.Models M φ y := by
  induction n generalizing x with
  | zero =>
    simp [RelIter]
  | succ k ih =>
    rw [AbstractExtension.boxIter_succ, AbstractExtension.models_iff, L_ext.eval_box,
      boxVal_eq_top_iff]
    constructor
    · intro h y hy
      rcases hy with ⟨z, hxz, hzy⟩
      have hz : L_ext.Models M (L_ext.boxIter k φ) z :=
        (AbstractExtension.models_iff L_ext M _ z).mpr (h z hxz)
      exact (ih z).mp hz y hzy
    · intro h z hxz
      rw [← AbstractExtension.models_iff]
      exact (ih z).mpr fun y hzy ↦ h y ⟨z, hxz, hzy⟩

/-- Satisfaction of `◊₁^n φ` at `(M, x)` iff `φ` holds at some `n`-step successor of `x`. -/
theorem models_diamond1Iter_iff {L : Type u} [HeytingAlgebra L] [Finite L] [Nontrivial L]
    (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M : KripkeModel.{u, u, u} L τ) (n : ℕ) (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M (L_ext.diamond1Iter n φ) x ↔
      ∃ y : M.W, RelIter M n x y ∧ L_ext.Models M φ y := by
  induction n generalizing x with
  | zero =>
    simp [RelIter]
  | succ k ih =>
    simp only [AbstractExtension.diamond1Iter_succ, L_ext.models_diamond1_iff]
    constructor
    · rintro ⟨z, hxz, hz⟩
      rcases (ih z).mp hz with ⟨y, hzy, hy⟩
      exact ⟨y, ⟨z, hxz, hzy⟩, hy⟩
    · rintro ⟨y, ⟨z, hxz, hzy⟩, hy⟩
      exact ⟨z, hxz, (ih z).mpr ⟨y, hzy, hy⟩⟩

end IteratedModality

/-! ### Countable chains of Kripke-model embeddings and direct-limit unions -/

/-- A countable directed chain `M_0 ↪ M_1 ↪ M_2 ↪ ⋯` of crisp `L`-valued Kripke models. -/
structure KripkeChain (L : Type u) (τ : Type v) : Type (max u v (w + 1)) where
  /-- The `n`-th Kripke model in the chain. -/
  model : ℕ → KripkeModel.{u, v, w} L τ
  /-- The Kripke-model embedding from stage `n` to stage `n + 1`. -/
  step : ∀ n : ℕ, KripkeEmbedding (model n) (model (n + 1))

namespace KripkeChain

section Union

variable {L : Type u} {τ : Type v} (C : KripkeChain.{u, v, w} L τ)

/-- The composite embedding `M_m ↪ M_{m + d}` along `d` steps of the chain. -/
def embedShift (m : ℕ) : ∀ d : ℕ, KripkeEmbedding (C.model m) (C.model (m + d))
  | 0 => KripkeEmbedding.refl (C.model m)
  | d + 1 => (C.step (m + d)).comp (embedShift m d)

theorem embedShift_zero (m : ℕ) (x : (C.model m).W) :
    C.embedShift m 0 x = x :=
  KripkeEmbedding.refl_apply (C.model m) x

theorem embedShift_succ (m d : ℕ) (x : (C.model m).W) :
    C.embedShift m (d + 1) x = C.step (m + d) (C.embedShift m d x) :=
  KripkeEmbedding.comp_apply (C.step (m + d)) (C.embedShift m d) x

/-- Casting along equal stage indices preserves `KripkeEmbedding`. -/
private def castEmbedding {m n : ℕ} (h : m = n) : KripkeEmbedding (C.model m) (C.model n) :=
  h ▸ KripkeEmbedding.refl (C.model m)

private theorem castEmbedding_rfl (m : ℕ) (x : (C.model m).W) :
    C.castEmbedding rfl x = x :=
  KripkeEmbedding.refl_apply (C.model m) x

/-- The transition embedding `M_m ↪ M_n` for `m ≤ n`. -/
def embedLE {m n : ℕ} (h : m ≤ n) : KripkeEmbedding (C.model m) (C.model n) :=
  (C.castEmbedding (Nat.add_sub_of_le h)).comp (C.embedShift m (n - m))

theorem embedLE_refl (m : ℕ) (x : (C.model m).W) :
    C.embedLE (le_refl m) x = x := by
  have hgen : ∀ (d : ℕ) (hd : d = 0) (heq : m + d = m),
      C.castEmbedding heq (C.embedShift m d x) = x := by
    rintro _ rfl heq
    rw [embedShift_zero, castEmbedding_rfl]
  rw [embedLE, KripkeEmbedding.comp_apply]
  exact hgen (m - m) (Nat.sub_self m) (Nat.add_sub_of_le (le_refl m))

private theorem embedShift_add (m d₁ d₂ : ℕ) (x : (C.model m).W) :
    C.castEmbedding (Nat.add_assoc m d₁ d₂) (C.embedShift (m + d₁) d₂ (C.embedShift m d₁ x)) =
      C.embedShift m (d₁ + d₂) x := by
  induction d₂ with
  | zero =>
    rw [embedShift_zero, castEmbedding_rfl]
    rfl
  | succ k ih =>
    have hstep : ∀ (a b : ℕ) (h : a = b) (z : (C.model a).W),
        C.castEmbedding (congrArg Nat.succ h) (C.step a z) =
          C.step b (C.castEmbedding h z) := by
      rintro a _ rfl z
      rw [castEmbedding_rfl, castEmbedding_rfl]
    rw [embedShift_succ, hstep _ _ (Nat.add_assoc m d₁ k), ih]
    exact (C.embedShift_succ m (d₁ + k) x).symm

theorem embedLE_trans {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (x : (C.model m).W) :
    C.embedLE hnk (C.embedLE hmn x) = C.embedLE (le_trans hmn hnk) x := by
  have hcast : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c) (z : (C.model a).W),
      C.castEmbedding hbc (C.castEmbedding hab z) = C.castEmbedding (hab.trans hbc) z := by
    rintro a _ _ rfl rfl z
    rw [castEmbedding_rfl, castEmbedding_rfl]
  have hshift_cast : ∀ {a b : ℕ} (hab : a = b) (d : ℕ) (z : (C.model a).W),
      C.embedShift b d (C.castEmbedding hab z) =
        C.castEmbedding (congrArg (· + d) hab) (C.embedShift a d z) := by
    rintro a _ rfl d z
    rw [castEmbedding_rfl, castEmbedding_rfl]
  simp only [embedLE, KripkeEmbedding.comp_apply]
  rw [hshift_cast (Nat.add_sub_of_le hmn) (k - n), hcast]
  have hsub : (n - m) + (k - n) = k - m := by omega
  have hkey : ∀ (d : ℕ) (hd : (n - m) + (k - n) = d) (heq : m + d = k),
      C.castEmbedding ((congrArg (· + (k - n)) (Nat.add_sub_of_le hmn)).trans
          (Nat.add_sub_of_le hnk))
        (C.embedShift (m + (n - m)) (k - n) (C.embedShift m (n - m) x)) =
      C.castEmbedding heq (C.embedShift m d x) := by
    rintro _ rfl heq
    rw [← C.embedShift_add m (n - m) (k - n) x, hcast]
  exact hkey (k - m) hsub (Nat.add_sub_of_le (le_trans hmn hnk))

theorem embedLE_step (n : ℕ) (x : (C.model n).W) :
    C.embedLE (Nat.le_succ n) x = C.step n x := by
  rw [embedLE, KripkeEmbedding.comp_apply]
  have h : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
  have hgen : ∀ (d : ℕ) (hd : d = 1) (heq : n + d = n + 1),
      C.castEmbedding heq (C.embedShift n d x) = C.step n x := by
    rintro _ rfl heq
    rw [embedShift_succ, embedShift_zero, castEmbedding_rfl]
    rfl
  exact hgen (n + 1 - n) h (Nat.add_sub_of_le (Nat.le_succ n))

/-- Equivalence relation on the disjoint union `Σ n, (C.model n).W` identifying elements that
eventually coincide along the chain embeddings. -/
private def equivRel (a b : Σ n : ℕ, (C.model n).W) : Prop :=
  ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), C.embedLE ha a.2 = C.embedLE hb b.2

private theorem equivRel_equivalence : Equivalence C.equivRel := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨a.1, le_rfl, le_rfl, rfl⟩
  · rintro a b ⟨k, ha, hb, h⟩
    exact ⟨k, hb, ha, h.symm⟩
  · rintro a b c ⟨k₁, ha₁, hb₁, h₁⟩ ⟨k₂, hb₂, hc₂, h₂⟩
    let k := max k₁ k₂
    have hk₁ : k₁ ≤ k := le_max_left k₁ k₂
    have hk₂ : k₂ ≤ k := le_max_right k₁ k₂
    refine ⟨k, le_trans ha₁ hk₁, le_trans hc₂ hk₂, ?_⟩
    rw [← C.embedLE_trans ha₁ hk₁, h₁, C.embedLE_trans hb₁ hk₁,
      ← C.embedLE_trans hb₂ hk₂, h₂, C.embedLE_trans hc₂ hk₂]

private def chainSetoid : Setoid (Σ n : ℕ, (C.model n).W) where
  r := C.equivRel
  iseqv := C.equivRel_equivalence

private theorem rel_lift_resp :
    ∀ (a₁ b₁ a₂ b₂ : Σ n : ℕ, (C.model n).W),
      C.equivRel a₁ a₂ → C.equivRel b₁ b₂ →
      (∃ (k : ℕ) (ha : a₁.1 ≤ k) (hb : b₁.1 ≤ k),
          (C.model k).R (C.embedLE ha a₁.2) (C.embedLE hb b₁.2)) =
        (∃ (k : ℕ) (ha : a₂.1 ≤ k) (hb : b₂.1 ≤ k),
          (C.model k).R (C.embedLE ha a₂.2) (C.embedLE hb b₂.2)) := by
  have hdir : ∀ {a₁ b₁ a₂ b₂ : Σ n : ℕ, (C.model n).W},
      C.equivRel a₁ a₂ → C.equivRel b₁ b₂ →
      (∃ (k : ℕ) (ha : a₁.1 ≤ k) (hb : b₁.1 ≤ k),
        (C.model k).R (C.embedLE ha a₁.2) (C.embedLE hb b₁.2)) →
      (∃ (k : ℕ) (ha : a₂.1 ≤ k) (hb : b₂.1 ≤ k),
        (C.model k).R (C.embedLE ha a₂.2) (C.embedLE hb b₂.2)) := by
    rintro a₁ b₁ a₂ b₂ ⟨ka, ha₁, ha₂, hA⟩ ⟨kb, hb₁, hb₂, hB⟩ ⟨kr, hr₁, hr₂, hR⟩
    let k := max kr (max ka kb)
    have hkr : kr ≤ k := le_max_left _ _
    have hka : ka ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hkb : kb ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨k, le_trans ha₂ hka, le_trans hb₂ hkb, ?_⟩
    have hR' : (C.model k).R (C.embedLE hkr (C.embedLE hr₁ a₁.2))
        (C.embedLE hkr (C.embedLE hr₂ b₁.2)) := (C.embedLE hkr).map_rel_iff.mpr hR
    rw [C.embedLE_trans hr₁ hkr, C.embedLE_trans hr₂ hkr] at hR'
    have hA' : C.embedLE (le_trans ha₁ hka) a₁.2 = C.embedLE (le_trans ha₂ hka) a₂.2 := by
      rw [← C.embedLE_trans ha₁ hka, hA, C.embedLE_trans ha₂ hka]
    have hB' : C.embedLE (le_trans hb₁ hkb) b₁.2 = C.embedLE (le_trans hb₂ hkb) b₂.2 := by
      rw [← C.embedLE_trans hb₁ hkb, hB, C.embedLE_trans hb₂ hkb]
    simpa only [hA', hB'] using hR'
  intro a₁ b₁ a₂ b₂ hA hB
  exact propext ⟨hdir hA hB, hdir (C.equivRel_equivalence.symm hA) (C.equivRel_equivalence.symm hB)⟩

private theorem val_lift_resp (p : τ) :
    ∀ (a₁ a₂ : Σ n : ℕ, (C.model n).W), C.equivRel a₁ a₂ →
      (C.model a₁.1).V p a₁.2 = (C.model a₂.1).V p a₂.2 := by
  rintro a₁ a₂ ⟨k, ha₁, ha₂, h⟩
  rw [← (C.embedLE ha₁).map_val p a₁.2, h, (C.embedLE ha₂).map_val p a₂.2]

/-- The direct-limit union `⋃_{n < ω} M_n` of a countable chain of Kripke-model embeddings. -/
def union : KripkeModel.{u, v, w} L τ where
  W := Quotient C.chainSetoid
  nonempty := ⟨Quotient.mk C.chainSetoid ⟨0, Classical.arbitrary (C.model 0).W⟩⟩
  R := Quotient.lift₂
    (fun a b ↦ ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k),
      (C.model k).R (C.embedLE ha a.2) (C.embedLE hb b.2))
    C.rel_lift_resp
  V p := Quotient.lift (fun a ↦ (C.model a.1).V p a.2) (C.val_lift_resp p)

/-- The canonical Kripke-model embedding `M_n ↪ ⋃_k M_k`. -/
def unionIncl (n : ℕ) : KripkeEmbedding (C.model n) C.union where
  toFun x := Quotient.mk C.chainSetoid ⟨n, x⟩
  inj' := by
    intro x y h
    have heq : C.equivRel ⟨n, x⟩ ⟨n, y⟩ := Quotient.exact h
    rcases heq with ⟨k, hx, hy, he⟩
    exact (C.embedLE hx).injective he
  map_rel_iff' := by
    intro x y
    change (∃ (k : ℕ) (hx : n ≤ k) (hy : n ≤ k),
      (C.model k).R (C.embedLE hx x) (C.embedLE hy y)) ↔ (C.model n).R x y
    constructor
    · rintro ⟨k, hx, hy, hR⟩
      exact (C.embedLE hx).map_rel_iff.mp hR
    · intro hR
      exact ⟨n, le_rfl, le_rfl, by simpa only [embedLE_refl] using hR⟩
  map_val' _ _ := rfl

/-- Compatibility of the canonical embeddings `unionIncl` with the chain transition maps. -/
theorem unionIncl_step (n : ℕ) (x : (C.model n).W) :
    C.unionIncl (n + 1) (C.step n x) = C.unionIncl n x := by
  apply Quotient.sound
  refine ⟨n + 1, le_rfl, Nat.le_succ n, ?_⟩
  rw [embedLE_refl, embedLE_step]

/-- Every element of `C.union` lies in the image of some stage `n`. -/
theorem exists_unionIncl_eq (u : C.union.W) :
    ∃ (n : ℕ) (x : (C.model n).W), C.unionIncl n x = u := by
  obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep u
  exact ⟨n, x, rfl⟩

end Union

end KripkeChain

/-- The Tarski Union Property for submodel chains implies `L_ext`-elementarity of the canonical
embeddings `M_n ↪ ⋃_k M_k` for any `L_ext`-elementary `KripkeChain`. -/
theorem AbstractExtension.HasTarskiUnionProperty.chainUnion_elementary
    {L : Type u} [HeytingAlgebra L] [Finite L]
    {L_ext : AbstractExtension.{u} L} (hTUP : L_ext.HasTarskiUnionProperty)
    {τ : Type u} (C : KripkeChain.{u, u, u} L τ)
    (helem : ∀ n : ℕ, L_ext.IsElementaryEmbedding (C.step n)) :
    ∀ n : ℕ, L_ext.IsElementaryEmbedding (C.unionIncl n) := by
  let M := C.union
  let W : ℕ → Set M.W := fun n ↦ Set.range (C.unionIncl n)
  have hmono : Monotone W := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step k hik ih =>
      intro u hu
      rcases ih hu with ⟨x, rfl⟩
      exact ⟨C.step k x, C.unionIncl_step k x⟩
  have hne : ∀ n, (W n).Nonempty := fun n ↦
    ⟨C.unionIncl n (Classical.arbitrary (C.model n).W), _, rfl⟩
  have hcover : ⋃ n, W n = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases C.exists_unionIncl_eq u with ⟨n, x, rfl⟩
    exact ⟨n, x, rfl⟩
  let isoStage : ∀ n, KripkeIso (C.model n) (M.submodel (W n) (hne n)) := fun n ↦
    { toEquiv := Equiv.ofBijective (fun x ↦ ⟨C.unionIncl n x, ⟨x, rfl⟩⟩)
        ⟨fun x y h ↦ (C.unionIncl n).injective (congrArg Subtype.val h),
         fun ⟨u, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
      map_rel_iff' := fun {x y} ↦ (C.unionIncl n).map_rel_iff
      map_val' := fun p x ↦ (C.unionIncl n).map_val p x }
  have hstage_elem : ∀ n,
      L_ext.IsElementaryInclusion M (hmono (Nat.le_succ n)) (hne n) (hne (n + 1)) := by
    intro n
    rw [AbstractExtension.isElementaryInclusion_iff, AbstractExtension.isElementaryEmbedding_iff]
    intro y
    rw [exact_value_recovery L_ext]
    intro φ
    rcases y with ⟨u, ⟨x, rfl⟩⟩
    have h1 : L_ext.eval (C.model n) φ x =
        L_ext.eval (M.submodel (W n) (hne n)) φ ⟨C.unionIncl n x, ⟨x, rfl⟩⟩ :=
      L_ext.eval_iso (isoStage n) φ x
    have h2 : L_ext.eval (C.model (n + 1)) φ (C.step n x) =
        L_ext.eval (M.submodel (W (n + 1)) (hne (n + 1))) φ
          ⟨C.unionIncl (n + 1) (C.step n x), ⟨C.step n x, rfl⟩⟩ :=
      L_ext.eval_iso (isoStage (n + 1)) φ (C.step n x)
    have hstep : L_ext.eval (C.model n) φ x = L_ext.eval (C.model (n + 1)) φ (C.step n x) :=
      (exact_value_recovery L_ext _ _ x _).mp
        ((AbstractExtension.isElementaryEmbedding_iff L_ext (C.step n)).mp (helem n) x) φ
    let y₀ : (M.submodel (W n) (hne n)).W := ⟨C.unionIncl n x, ⟨x, rfl⟩⟩
    have hsub : (⟨C.unionIncl (n + 1) (C.step n x), ⟨C.step n x, rfl⟩⟩ :
        (M.submodel (W (n + 1)) (hne (n + 1))).W) =
        KripkeEmbedding.ofSubmodelInclusion M (hmono (Nat.le_succ n)) (hne n) (hne (n + 1))
          y₀ :=
      Subtype.ext ((C.unionIncl_step n x).trans
        (KripkeEmbedding.ofSubmodelInclusion_apply M (hmono (Nat.le_succ n))
          (hne n) (hne (n + 1)) y₀).symm)
    rw [← h1, hstep, h2, hsub]
  have hsub_elem := hTUP.elementarySubmodel M W hmono hne hcover hstage_elem
  intro n
  rw [AbstractExtension.isElementaryEmbedding_iff]
  intro x
  rw [exact_value_recovery L_ext]
  intro φ
  let y : (M.submodel (W n) (hne n)).W := ⟨C.unionIncl n x, ⟨x, rfl⟩⟩
  have h1 : L_ext.eval (C.model n) φ x = L_ext.eval (M.submodel (W n) (hne n)) φ y :=
    L_ext.eval_iso (isoStage n) φ x
  have hsub_n := (AbstractExtension.isElementaryEmbedding_iff L_ext _).mp
    ((AbstractExtension.isElementarySubmodel_iff L_ext M (W n) (hne n)).mp (hsub_elem n))
  have h2 := (exact_value_recovery L_ext (M.submodel (W n) (hne n)) M y
    (KripkeEmbedding.ofSubmodel M (W n) (hne n) y)).mp (hsub_n y) φ
  rw [KripkeEmbedding.ofSubmodel_apply] at h2
  exact h1.trans h2

/-! ### Proposition 5: Realization extension (`prop:realization`, `main.tex:854-1084`) -/

section Realization

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- Expanded signature `τ⁺` for Proposition 5 (`prop:realization`), adjoining a fresh marker
variable `P_s` for each state `s` of `U` and a fresh witness variable `Q_{s, Γ}` for each state
`s` and each `L_ext`-successor type `Γ` at `(U, s)`. -/
private inductive RealizeVar (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (U : KripkeModel.{u, u, u} L τ) : Type u where
  | base : τ → RealizeVar L_ext U
  | state : U.W → RealizeVar L_ext U
  | succType : (s : U.W) → { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ } →
      RealizeVar L_ext U

private def realizeBaseEmb (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (U : KripkeModel.{u, u, u} L τ) : τ ↪ RealizeVar L_ext U where
  toFun := RealizeVar.base
  inj' _ _ h := by injection h

/-- Clause index for the compactness theory `Σ` (`(E1)`–`(E6)`) in `prop:realization`. -/
private inductive RealizeClause (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M : KripkeModel.{u, u, u} L τ) (w : M.W) : Type u where
  | e1 : (s : (unravelling M w).W) → RealizeClause L_ext M w
  | e2 : (s t : (unravelling M w).W) → s ≠ t →
      unravellingDepth s = unravellingDepth t → RealizeClause L_ext M w
  | e3 : (s t : (unravelling M w).W) → (unravelling M w).R s t → RealizeClause L_ext M w
  | e4 : (s : (unravelling M w).W) →
      (θ : L_ext.Form τ) → θ ∈ L_ext.theory (unravelling M w) s → RealizeClause L_ext M w
  | e5 : (s : (unravelling M w).W) →
      (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType (unravelling M w) s Γ }) →
      RealizeClause L_ext M w
  | e6 : (s : (unravelling M w).W) →
      (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType (unravelling M w) s Γ }) →
      (γ : L_ext.Form τ) → γ ∈ Γ.1 → RealizeClause L_ext M w

private def realizeFormula (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M : KripkeModel.{u, u, u} L τ) (w : M.W) :
    RealizeClause L_ext M w → L_ext.Form (RealizeVar L_ext (unravelling M w))
  | .e1 s =>
      L_ext.diamond1Iter (unravellingDepth s) (L_ext.ofFML (.var (.state s)))
  | .e2 s t _ _ =>
      L_ext.boxIter (unravellingDepth s)
        (L_ext.or (L_ext.test ⊥ (L_ext.ofFML (.var (.state s))))
          (L_ext.test ⊥ (L_ext.ofFML (.var (.state t)))))
  | .e3 s t _ =>
      L_ext.boxIter (unravellingDepth s)
        (L_ext.or (L_ext.test ⊥ (L_ext.ofFML (.var (.state s))))
          (L_ext.diamond1 (L_ext.ofFML (.var (.state t)))))
  | .e4 s θ _ =>
      L_ext.boxIter (unravellingDepth s)
        (L_ext.or (L_ext.test ⊥ (L_ext.ofFML (.var (.state s))))
          (L_ext.map (realizeBaseEmb L_ext (unravelling M w)) θ))
  | .e5 s Γ =>
      L_ext.boxIter (unravellingDepth s)
        (L_ext.or (L_ext.test ⊥ (L_ext.ofFML (.var (.state s))))
          (L_ext.diamond1 (L_ext.ofFML (.var (.succType s Γ)))))
  | .e6 s Γ γ _ =>
      L_ext.boxIter (unravellingDepth s + 1)
        (L_ext.or (L_ext.test ⊥ (L_ext.ofFML (.var (.succType s Γ))))
          (L_ext.map (realizeBaseEmb L_ext (unravelling M w)) γ))

/-- Helper: if `L_ext.Models M (L_ext.or (L_ext.test ⊥ φ) ψ) x` and `L_ext.Models M φ x` over a
nontrivial Heyting algebra, then `L_ext.Models M ψ x`. -/
private theorem models_of_or_test_bot [Nontrivial L] (L_ext : AbstractExtension.{u} L)
    {τ : Type u} {M : KripkeModel.{u, u, u} L τ} {φ ψ : L_ext.Form τ} {x : M.W}
    (hor : L_ext.Models M (L_ext.or (L_ext.test ⊥ φ) ψ) x)
    (hφ : L_ext.Models M φ x) : L_ext.Models M ψ x := by
  rw [AbstractExtension.models_iff] at hor hφ ⊢
  rw [L_ext.eval_or, L_ext.eval_test, hφ, exactTest_of_ne top_ne_bot, bot_sup_eq] at hor
  exact hor

/-- **Proposition 5 (`prop:realization`, `main.tex:854-1084`)**: Realization extension. Let
`L_ext` be compact and strongly invariant under bisimulation. For every pointed `τ`-model
`(M, w)`, its unravelling `U = M_w` admits an `L_ext`-elementary embedding `f : U → K` into an
unravelled model `K = (B₀)_b` such that every `L_ext`-successor type at `s ∈ U` is realized by
a successor of `f(s)` in `K`. -/
theorem realization_extension
    (L_ext : AbstractExtension.{u} L)
    (hComp : L_ext.IsCompact) (hBisim : L_ext.IsStronglyBisimInvariant)
    {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (w : M.W) :
    ∃ (B₀ : KripkeModel.{u, u, u} L τ) (b : B₀.W)
      (f : KripkeEmbedding (unravelling M w) (unravelling B₀ b)),
      L_ext.IsElementaryEmbedding f ∧
      ∀ (s : (unravelling M w).W) (Γ : Set (L_ext.Form τ)),
        L_ext.IsSuccessorType (unravelling M w) s Γ →
        ∃ u : (unravelling B₀ b).W,
          (unravelling B₀ b).R (f s) u ∧ L_ext.ModelsSet (unravelling B₀ b) Γ u := by
  by_cases hL : Nontrivial L
  · -- Main case: nontrivial finite Heyting algebra (`⊥ ≠ ⊤`).
    classical
    let U := unravelling M w
    let ι := realizeBaseEmb L_ext U
    let theorySet : Set (L_ext.Form (RealizeVar L_ext U)) :=
      Set.range (realizeFormula L_ext M w)
    -- Step 1: Finite satisfiability of `theorySet` in an expansion `U⁺` of `U`.
    have hfin : ∀ S₀ : Finset (L_ext.Form (RealizeVar L_ext U)),
        (S₀ : Set (L_ext.Form (RealizeVar L_ext U))) ⊆ theorySet →
        ∃ (U' : KripkeModel.{u, u, u} L (RealizeVar L_ext U)) (r' : U'.W),
          L_ext.ModelsSet U' (S₀ : Set (L_ext.Form (RealizeVar L_ext U))) r' := by
      intro S₀ hS₀
      have hcl : ∀ φ : { ψ // ψ ∈ S₀ }, ∃ c : RealizeClause L_ext M w,
          realizeFormula L_ext M w c = φ.1 := fun φ ↦ hS₀ φ.2
      let C₀ : Finset (RealizeClause L_ext M w) := S₀.attach.image fun φ ↦ (hcl φ).choose
      -- For each `(s, Γ)`, collect the finitely many `γ ∈ Γ` appearing in `(E6)` clauses of `C₀`.
      let slice : (s : U.W) →
          (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ }) →
          Finset (L_ext.Form τ) := fun s Γ ↦
        C₀.biUnion fun c ↦
          match c with
          | .e6 s' Γ' γ _ => if s' = s ∧ HEq Γ' Γ then {γ} else ∅
          | _ => ∅
      have hslice_sub : ∀ (s : U.W)
          (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ }),
          (slice s Γ : Set (L_ext.Form τ)) ⊆ Γ.1 := by
        intro s Γ γ hγ
        rw [Finset.mem_coe, Finset.mem_biUnion] at hγ
        rcases hγ with ⟨c, _, hc⟩
        cases c with
        | e1 _ | e2 _ _ _ _ | e3 _ _ _ | e4 _ _ _ | e5 _ _ => simp at hc
        | e6 s' Γ' γ' hγ' =>
          dsimp only at hc
          split_ifs at hc with hpair
          · rcases hpair with ⟨rfl, hΓeq⟩
            have hΓeq' : Γ' = Γ := eq_of_heq hΓeq
            subst hΓeq'
            rw [Finset.mem_singleton] at hc
            exact hc ▸ hγ'
          · simp at hc
      have hsucc : ∀ (s : U.W)
          (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ }),
          ∃ y : U.W, U.R s y ∧ L_ext.ModelsSet U (slice s Γ : Set (L_ext.Form τ)) y :=
        fun s Γ ↦
          (AbstractExtension.isSuccessorType_iff L_ext U s Γ.1).mp Γ.2 (slice s Γ)
            (hslice_sub s Γ)
      let witness : (s : U.W) →
          (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ }) → U.W :=
        fun s Γ ↦ (hsucc s Γ).choose
      have hwitness_rel : ∀ s Γ, U.R s (witness s Γ) :=
        fun s Γ ↦ (hsucc s Γ).choose_spec.1
      have hwitness_sat : ∀ s Γ, L_ext.ModelsSet U (slice s Γ : Set (L_ext.Form τ))
          (witness s Γ) :=
        fun s Γ ↦ (hsucc s Γ).choose_spec.2
      let Uplus : KripkeModel.{u, u, u} L (RealizeVar L_ext U) :=
        { W := U.W
          nonempty := U.nonempty
          R := U.R
          V := fun v u ↦
            match v with
            | .base p => U.V p u
            | .state s => if u = s then ⊤ else ⊥
            | .succType s Γ => if u = witness s Γ then ⊤ else ⊥ }
      have heval_map_U : ∀ (θ : L_ext.Form τ) (u : Uplus.W),
          L_ext.eval Uplus (L_ext.map ι θ) u = L_ext.eval U θ u :=
        fun θ u ↦ L_ext.eval_map ι Uplus θ u
      have hV_state : ∀ (s : U.W) (u : Uplus.W), Uplus.V (.state s) u = if u = s then ⊤ else ⊥ :=
        fun _ _ ↦ rfl
      have hV_succ : ∀ (s : U.W)
          (Γ : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ }) (u : Uplus.W),
          Uplus.V (.succType s Γ) u = if u = witness s Γ then ⊤ else ⊥ :=
        fun _ _ _ ↦ rfl
      let r₀ : Uplus.W := unravellingRoot M w
      refine ⟨Uplus, r₀, ?_⟩
      rw [AbstractExtension.modelsSet_iff]
      intro φ hφ
      have hc_mem : (hcl ⟨φ, hφ⟩).choose ∈ C₀ :=
        Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩
      have hc_eq : realizeFormula L_ext M w (hcl ⟨φ, hφ⟩).choose = φ :=
        (hcl ⟨φ, hφ⟩).choose_spec
      rw [← hc_eq]
      generalize hcdef : (hcl ⟨φ, hφ⟩).choose = c at hc_mem
      cases c with
      | e1 s =>
        rw [realizeFormula, models_diamond1Iter_iff]
        refine ⟨s, (relIter_reduct Uplus ι (unravellingDepth s) r₀ s).mp
          (unravelling_relIter_root s), ?_⟩
        rw [AbstractExtension.models_iff, L_ext.eval_ofFML, Formula.eval_var, hV_state]
        simp
      | e2 s t hne hdep =>
        rw [realizeFormula, models_boxIter_iff]
        intro u _
        rw [AbstractExtension.models_iff, L_ext.eval_or, L_ext.eval_test, L_ext.eval_test,
          L_ext.eval_ofFML, L_ext.eval_ofFML, Formula.eval_var, Formula.eval_var,
          hV_state, hV_state]
        by_cases hus : u = s
        · have hut : u ≠ t := hus ▸ hne
          simp only [hut, ↓reduceIte, exactTest_self, sup_top_eq]
        · simp only [hus, ↓reduceIte, exactTest_self, top_sup_eq]
      | e3 s t hst =>
        rw [realizeFormula, models_boxIter_iff]
        intro u _
        rw [AbstractExtension.models_iff, L_ext.eval_or, L_ext.eval_test, L_ext.eval_ofFML,
          Formula.eval_var, hV_state]
        by_cases hus : u = s
        · subst hus
          have hdia : L_ext.Models Uplus (L_ext.diamond1 (L_ext.ofFML (.var (.state t)))) u := by
            rw [L_ext.models_diamond1_iff]
            refine ⟨t, hst, ?_⟩
            rw [AbstractExtension.models_iff, L_ext.eval_ofFML, Formula.eval_var, hV_state]
            simp
          rw [AbstractExtension.models_iff] at hdia
          rw [hdia, sup_top_eq]
        · simp only [hus, ↓reduceIte, exactTest_self, top_sup_eq]
      | e4 s θ hθ =>
        rw [realizeFormula, models_boxIter_iff]
        intro u _
        rw [AbstractExtension.models_iff, L_ext.eval_or, L_ext.eval_test, L_ext.eval_ofFML,
          Formula.eval_var, hV_state, heval_map_U]
        by_cases hus : u = s
        · subst hus
          have hθ' : L_ext.eval U θ u = ⊤ :=
            (AbstractExtension.models_iff L_ext U θ u).mp
              ((AbstractExtension.mem_theory_iff L_ext U u θ).mp hθ)
          rw [hθ', sup_top_eq]
        · simp only [hus, ↓reduceIte, exactTest_self, top_sup_eq]
      | e5 s Γ =>
        rw [realizeFormula, models_boxIter_iff]
        intro u _
        rw [AbstractExtension.models_iff, L_ext.eval_or, L_ext.eval_test, L_ext.eval_ofFML,
          Formula.eval_var, hV_state]
        by_cases hus : u = s
        · subst hus
          have hdia : L_ext.Models Uplus
              (L_ext.diamond1 (L_ext.ofFML (.var (.succType u Γ)))) u := by
            rw [L_ext.models_diamond1_iff]
            refine ⟨witness u Γ, hwitness_rel u Γ, ?_⟩
            rw [AbstractExtension.models_iff, L_ext.eval_ofFML, Formula.eval_var, hV_succ]
            simp
          rw [AbstractExtension.models_iff] at hdia
          rw [hdia, sup_top_eq]
        · simp only [hus, ↓reduceIte, exactTest_self, top_sup_eq]
      | e6 s Γ γ hγ =>
        rw [realizeFormula, models_boxIter_iff]
        intro u _
        rw [AbstractExtension.models_iff, L_ext.eval_or, L_ext.eval_test, L_ext.eval_ofFML,
          Formula.eval_var, hV_succ, heval_map_U]
        by_cases huw : u = witness s Γ
        · subst huw
          have hγ_mem : γ ∈ slice s Γ := by
            rw [Finset.mem_biUnion]
            refine ⟨.e6 s Γ γ hγ, hc_mem, ?_⟩
            simp
          have hγ_sat : L_ext.eval U γ (witness s Γ) = ⊤ :=
            (AbstractExtension.models_iff L_ext U γ (witness s Γ)).mp
              ((AbstractExtension.modelsSet_iff L_ext U _ _).mp (hwitness_sat s Γ) γ hγ_mem)
          rw [hγ_sat, sup_top_eq]
        · simp only [huw, ↓reduceIte, exactTest_self, top_sup_eq]
    -- Step 2: Apply compactness of `L_ext` to obtain `(B, b) ⊨ theorySet`.
    obtain ⟨B, b, hB⟩ := hComp.satisfiable theorySet hfin
    have hB_clause : ∀ c : RealizeClause L_ext M w,
        L_ext.Models B (realizeFormula L_ext M w c) b :=
      fun c ↦ (AbstractExtension.modelsSet_iff L_ext B theorySet b).mp hB _ ⟨c, rfl⟩
    let B₀ := B.reduct ι
    let b₀ : B₀.W := b
    let K := unravelling B₀ b₀
    -- Equation (5): exact values of original-signature formulas transfer from `K` to `B`.
    have heq5 : ∀ (θ : L_ext.Form τ) (u : K.W),
        L_ext.eval K θ u = L_ext.eval B (L_ext.map ι θ) u.1 := by
      intro θ u
      exact (hBisim.eval_eq (unravelling_bisimilar B₀ b₀ u) θ).trans (L_ext.eval_map ι B θ u.1).symm
    -- Step 3: Recursively construct `f : U → K` on `PathTo M w x`.
    let stepWitness : ∀ {x y : M.W} (q : PathTo M w x) (hq : M.R x y)
        (prev : { u : K.W // unravellingDepth u = pathDepth q ∧
          L_ext.Models B (L_ext.ofFML (.var (.state ⟨x, q⟩))) u.1 }),
        { c : B₀.W // B₀.R prev.1.1 c ∧
          L_ext.Models B (L_ext.ofFML (.var (.state ⟨y, .cons q hq⟩))) c } := by
      intro x y q hq prev
      let s : U.W := ⟨x, q⟩
      let t : U.W := ⟨y, .cons q hq⟩
      have hst : U.R s t := unravelling_rel_extend s hq
      have hrel : RelIter B (unravellingDepth s) b prev.1.1 := by
        have hp : RelIter B₀ (pathDepth prev.1.2) b₀ prev.1.1 := pathTo_relIter prev.1.2
        have hp' : RelIter B (pathDepth prev.1.2) b prev.1.1 :=
          (relIter_reduct B ι (pathDepth prev.1.2) b prev.1.1).mp hp
        have hd : pathDepth prev.1.2 = unravellingDepth s := prev.2.1
        exact hd ▸ hp'
      have he3 := (models_boxIter_iff L_ext B (unravellingDepth s) _ b).mp
        (hB_clause (.e3 s t hst)) prev.1.1 hrel
      have hdia := models_of_or_test_bot L_ext he3 prev.2.2
      have hex := (L_ext.models_diamond1_iff B _ prev.1.1).mp hdia
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
    let buildPath : ∀ {x : M.W} (p : PathTo M w x),
        { u : K.W // unravellingDepth u = pathDepth p ∧
          L_ext.Models B (L_ext.ofFML (.var (.state ⟨x, p⟩))) u.1 } :=
      fun p ↦ PathTo.rec
        (motive := fun x p ↦
          { u : K.W // unravellingDepth u = pathDepth p ∧
            L_ext.Models B (L_ext.ofFML (.var (.state ⟨x, p⟩))) u.1 })
        (by
          have hroot : L_ext.Models B (L_ext.ofFML (.var (.state (unravellingRoot M w)))) b := by
            have h1 := hB_clause (.e1 (unravellingRoot M w))
            simpa only [realizeFormula, unravellingDepth_root,
              AbstractExtension.diamond1Iter_zero] using h1
          exact ⟨unravellingRoot B₀ b₀, rfl, hroot⟩)
        (fun {x y} q hq prev ↦
          let wstep := stepWitness q hq prev
          ⟨unravellingExtend prev.1 wstep.2.1,
            congrArg Nat.succ prev.2.1,
            wstep.2.2⟩)
        p
    let fFun : U.W → K.W := fun s ↦ (buildPath s.2).1
    have hf_depth : ∀ s : U.W, unravellingDepth (fFun s) = unravellingDepth s :=
      fun s ↦ (buildPath s.2).2.1
    have hf_state : ∀ s : U.W,
        L_ext.Models B (L_ext.ofFML (.var (.state s))) (fFun s).1 :=
      fun s ↦ (buildPath s.2).2.2
    have hf_rel_B : ∀ s : U.W, RelIter B (unravellingDepth s) b (fFun s).1 := by
      intro s
      have hp : RelIter B₀ (pathDepth (fFun s).2) b₀ (fFun s).1 := pathTo_relIter (fFun s).2
      have hp' : RelIter B (pathDepth (fFun s).2) b (fFun s).1 :=
        (relIter_reduct B ι (pathDepth (fFun s).2) b (fFun s).1).mp hp
      have hd : pathDepth (fFun s).2 = unravellingDepth s := hf_depth s
      exact hd ▸ hp'
    -- Equation (7): `fFun` preserves `R`.
    have hf_forth : ∀ {s t : U.W}, U.R s t → K.R (fFun s) (fFun t) := by
      intro s t hst
      rcases t with ⟨y, p⟩
      cases p with
      | nil => exact False.elim hst
      | cons q hq =>
        change s = ⟨_, q⟩ at hst
        subst hst
        exact unravelling_rel_extend (buildPath q).1 (stepWitness q hq (buildPath q)).2.1
    -- Injectivity of `fFun` via `(E2)`.
    have hf_inj : Function.Injective fFun := by
      intro s t hst
      by_contra hne
      have hdep : unravellingDepth s = unravellingDepth t := by
        rw [← hf_depth s, ← hf_depth t, hst]
      have he2 := (models_boxIter_iff L_ext B (unravellingDepth s) _ b).mp
        (hB_clause (.e2 s t hne hdep)) (fFun s).1 (hf_rel_B s)
      have ht_at_s : L_ext.Models B (L_ext.ofFML (.var (.state t))) (fFun s).1 :=
        hst ▸ hf_state t
      have hbot := models_of_or_test_bot L_ext he2 (hf_state s)
      let pt : B.W := (fFun s).1
      have hbot' : L_ext.eval B (L_ext.test ⊥ (L_ext.ofFML (.var (.state t)))) pt = ⊤ :=
        (AbstractExtension.models_iff L_ext B _ pt).mp hbot
      have ht' : L_ext.eval B (L_ext.ofFML (.var (.state t))) pt = ⊤ :=
        (AbstractExtension.models_iff L_ext B _ pt).mp ht_at_s
      rw [L_ext.eval_test, ht', exactTest_of_ne top_ne_bot] at hbot'
      exact bot_ne_top hbot'
    -- Equation (8): `fFun` reflects `R` using unique immediate predecessors in `K`.
    have hf_rel_iff : ∀ {s t : U.W}, K.R (fFun s) (fFun t) ↔ U.R s t := by
      intro s t
      refine ⟨?_, hf_forth⟩
      intro hR
      rcases t with ⟨y, p⟩
      cases p with
      | nil =>
        have hzero : unravellingDepth (fFun ⟨w, .nil⟩) = 0 := hf_depth ⟨w, .nil⟩
        have hsucc := unravelling_rel_depth hR
        omega
      | cons q hq =>
        have hprev : K.R (fFun ⟨_, q⟩) (fFun ⟨_, .cons q hq⟩) :=
          hf_forth (unravelling_rel_extend ⟨_, q⟩ hq)
        have hfeq : fFun s = fFun ⟨_, q⟩ := unravelling_unique_pred hR hprev
        have hseq : s = ⟨_, q⟩ := hf_inj hfeq
        rw [hseq]
        exact unravelling_rel_extend ⟨_, q⟩ hq
    -- Equations (9)-(10): `L_ext`-elementarity of `fFun`.
    have hf_th : ∀ s : U.W, L_ext.theory U s = L_ext.theory K (fFun s) := by
      intro s
      have hsub : L_ext.theory U s ⊆ L_ext.theory K (fFun s) := by
        intro θ hθ
        have he4 := (models_boxIter_iff L_ext B (unravellingDepth s) _ b).mp
          (hB_clause (.e4 s θ hθ)) (fFun s).1 (hf_rel_B s)
        have hBθ := models_of_or_test_bot L_ext he4 (hf_state s)
        rw [AbstractExtension.mem_theory_iff, AbstractExtension.models_iff, heq5 θ (fFun s)]
        exact (AbstractExtension.models_iff L_ext B _ _).mp hBθ
      ext θ
      refine ⟨fun h ↦ hsub h, fun h ↦ ?_⟩
      by_contra hnot
      have hN : L_ext.boolN θ ∈ L_ext.theory U s :=
        (AbstractExtension.mem_theory_iff L_ext U s _).mpr
          ((L_ext.models_boolN_iff U θ s).mpr
            (fun hm ↦ hnot ((AbstractExtension.mem_theory_iff L_ext U s θ).mpr hm)))
      have hNK : L_ext.Models K (L_ext.boolN θ) (fFun s) :=
        (AbstractExtension.mem_theory_iff L_ext K (fFun s) _).mp (hsub hN)
      exact ((L_ext.models_boolN_iff K θ (fFun s)).mp hNK)
        ((AbstractExtension.mem_theory_iff L_ext K (fFun s) θ).mp h)
    -- Assemble the `KripkeEmbedding f : U → K`.
    let f : KripkeEmbedding U K :=
      { toFun := fFun
        inj' := hf_inj
        map_rel_iff' := hf_rel_iff
        map_val' := fun p s ↦ by
          have h := (exact_value_recovery L_ext U K s (fFun s)).mp (hf_th s)
            (L_ext.ofFML (.var p))
          simpa only [L_ext.eval_ofFML, Formula.eval_var] using h.symm }
    have hf_elem : L_ext.IsElementaryEmbedding f :=
      (AbstractExtension.isElementaryEmbedding_iff L_ext f).mpr hf_th
    refine ⟨B₀, b₀, f, hf_elem, ?_⟩
    -- Step 4: Realization of every `L_ext`-successor type `Γ` at `(U, s)` via `(E5)`–`(E6)`.
    intro s Γ hΓ
    let Γpack : { Γ : Set (L_ext.Form τ) // L_ext.IsSuccessorType U s Γ } := ⟨Γ, hΓ⟩
    have he5 := (models_boxIter_iff L_ext B (unravellingDepth s) _ b).mp
      (hB_clause (.e5 s Γpack)) (fFun s).1 (hf_rel_B s)
    have hdia := models_of_or_test_bot L_ext he5 (hf_state s)
    rcases (L_ext.models_diamond1_iff B _ (fFun s).1).mp hdia with ⟨c, hcR, hcQ⟩
    let u : K.W := unravellingExtend (fFun s) hcR
    refine ⟨u, unravelling_rel_extend (fFun s) hcR, ?_⟩
    rw [AbstractExtension.modelsSet_iff]
    intro γ hγ
    have hrel_c : RelIter B (unravellingDepth s + 1) b c := (hf_rel_B s).snoc hcR
    have he6 := (models_boxIter_iff L_ext B (unravellingDepth s + 1) _ b).mp
      (hB_clause (.e6 s Γpack γ hγ)) c hrel_c
    have hBγ := models_of_or_test_bot L_ext he6 hcQ
    rw [AbstractExtension.models_iff, heq5 γ u]
    exact (AbstractExtension.models_iff L_ext B _ _).mp hBγ
  · -- Degenerate case: `Subsingleton L` (`⊥ = ⊤`), where `U` already realizes all types.
    have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
    refine ⟨M, w, KripkeEmbedding.refl (unravelling M w), ?_, ?_⟩
    · rw [AbstractExtension.isElementaryEmbedding_iff]
      intro s
      rw [exact_value_recovery L_ext]
      intro _
      exact Subsingleton.elim _ _
    · intro s Γ hΓ
      rcases (AbstractExtension.isSuccessorType_iff L_ext _ s Γ).mp hΓ ∅ (by simp) with
        ⟨u, hsu, _⟩
      refine ⟨u, ?_, (AbstractExtension.modelsSet_iff L_ext _ Γ u).mpr fun _ _ ↦ ?_⟩
      · rw [KripkeEmbedding.refl_apply]
        exact hsu
      · rw [AbstractExtension.models_iff]
        exact Subsingleton.elim _ _

end Realization

/-! ### Proposition 6: Saturated elementary extension (`prop:saturated`, `main.tex:1087-1169`) -/

section Saturated

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- Bundled stage in the `ω`-iteration of `realization_extension`. -/
private structure UnravelledStage (L : Type u) (τ : Type u) : Type (u + 1) where
  base : KripkeModel.{u, u, u} L τ
  root : base.W

/-- **Proposition 6 (`prop:saturated`, `main.tex:1087-1169`)**: Saturated elementary extension.
If `L_ext` is compact, has the Tarski Union Property, and is strongly invariant under
bisimulation, then every unravelling `M_w` admits an `L_ext`-elementary embedding into an
`L_ext`-saturated model `K`. -/
theorem saturated_elementary_extension
    (L_ext : AbstractExtension.{u} L)
    (hComp : L_ext.IsCompact) (hTUP : L_ext.HasTarskiUnionProperty)
    (hBisim : L_ext.IsStronglyBisimInvariant)
    {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (w : M.W) :
    ∃ (K : KripkeModel.{u, u, u} L τ) (f : KripkeEmbedding (unravelling M w) K),
      L_ext.IsElementaryEmbedding f ∧ L_ext.IsSaturated K := by
  by_cases hL : Nontrivial L
  · -- Main case: iterate `realization_extension` `ω` times and apply TUP.
    let nextStage : UnravelledStage L τ → UnravelledStage L τ := fun st ↦
      let h := realization_extension L_ext hComp hBisim st.base st.root
      ⟨h.choose, h.choose_spec.choose⟩
    let nextEmb : ∀ st : UnravelledStage L τ,
        KripkeEmbedding (unravelling st.base st.root)
          (unravelling (nextStage st).base (nextStage st).root) := fun st ↦
      (realization_extension L_ext hComp hBisim st.base st.root).choose_spec.choose_spec.choose
    have hnext_elem : ∀ st : UnravelledStage L τ,
        L_ext.IsElementaryEmbedding (nextEmb st) := fun st ↦
      (realization_extension L_ext hComp hBisim
        st.base st.root).choose_spec.choose_spec.choose_spec.1
    have hnext_real : ∀ (st : UnravelledStage L τ)
        (s : (unravelling st.base st.root).W) (Γ : Set (L_ext.Form τ)),
        L_ext.IsSuccessorType (unravelling st.base st.root) s Γ →
        ∃ u : (unravelling (nextStage st).base (nextStage st).root).W,
          (unravelling (nextStage st).base (nextStage st).root).R (nextEmb st s) u ∧
          L_ext.ModelsSet (unravelling (nextStage st).base (nextStage st).root) Γ u := fun st ↦
      (realization_extension L_ext hComp hBisim
        st.base st.root).choose_spec.choose_spec.choose_spec.2
    let stage : ℕ → UnravelledStage L τ := Nat.rec ⟨M, w⟩ (fun _ st ↦ nextStage st)
    let C : KripkeChain.{u, u, u} L τ :=
      { model := fun n ↦ unravelling (stage n).base (stage n).root
        step := fun n ↦ nextEmb (stage n) }
    have hC_elem : ∀ n : ℕ, L_ext.IsElementaryEmbedding (C.step n) :=
      fun n ↦ hnext_elem (stage n)
    have hU_elem : ∀ n : ℕ, L_ext.IsElementaryEmbedding (C.unionIncl n) :=
      hTUP.chainUnion_elementary C hC_elem
    refine ⟨C.union, C.unionIncl 0, hU_elem 0, ?_⟩
    -- Prove that `C.union` is `L_ext`-saturated.
    rw [AbstractExtension.isSaturated_iff]
    intro x Γ hΓ
    rcases C.exists_unionIncl_eq x with ⟨n, x₀, rfl⟩
    -- Show `Γ` is an `L_ext`-successor type at `(C.model n, x₀)` via `◊₁ (⋀ l)`.
    have hΓ_n : L_ext.IsSuccessorType (C.model n) x₀ Γ := by
      rw [isSuccessorType_iff_diamond1_bigAnd]
      intro l hl
      have hdia_ω : L_ext.Models C.union (L_ext.diamond1 (L_ext.bigAnd l)) (C.unionIncl n x₀) :=
        (isSuccessorType_iff_diamond1_bigAnd L_ext C.union (C.unionIncl n x₀) Γ).mp hΓ l hl
      have hmem : L_ext.diamond1 (L_ext.bigAnd l) ∈ L_ext.theory C.union (C.unionIncl n x₀) :=
        (AbstractExtension.mem_theory_iff L_ext C.union _ _).mpr hdia_ω
      have hth_n := (AbstractExtension.isElementaryEmbedding_iff L_ext (C.unionIncl n)).mp
        (hU_elem n) x₀
      rw [← hth_n] at hmem
      exact (AbstractExtension.mem_theory_iff L_ext (C.model n) x₀ _).mp hmem
    -- Realize `Γ` at stage `n + 1` and push forward into `C.union`.
    rcases hnext_real (stage n) x₀ Γ hΓ_n with ⟨z, hzR, hzΓ⟩
    refine ⟨C.unionIncl (n + 1) z, ?_, ?_⟩
    · rw [← C.unionIncl_step n x₀]
      exact (C.unionIncl (n + 1)).map_rel_iff.mpr hzR
    · rw [AbstractExtension.modelsSet_iff]
      intro γ hγ
      have hmem : γ ∈ L_ext.theory (C.model (n + 1)) z :=
        (AbstractExtension.mem_theory_iff L_ext _ z γ).mpr
          ((AbstractExtension.modelsSet_iff L_ext _ Γ z).mp hzΓ γ hγ)
      have hth_s := (AbstractExtension.isElementaryEmbedding_iff L_ext (C.unionIncl (n + 1))).mp
        (hU_elem (n + 1)) z
      rw [hth_s] at hmem
      exact (AbstractExtension.mem_theory_iff L_ext C.union _ γ).mp hmem
  · -- Degenerate case: `Subsingleton L` (`⊥ = ⊤`), where `unravelling M w` is already saturated.
    have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
    refine ⟨unravelling M w, KripkeEmbedding.refl (unravelling M w), ?_, ?_⟩
    · rw [AbstractExtension.isElementaryEmbedding_iff]
      intro s
      rw [exact_value_recovery L_ext]
      intro _
      exact Subsingleton.elim _ _
    · rw [AbstractExtension.isSaturated_iff]
      intro s Γ hΓ
      rcases (AbstractExtension.isSuccessorType_iff L_ext _ s Γ).mp hΓ ∅ (by simp) with
        ⟨u, hsu, _⟩
      refine ⟨u, hsu, (AbstractExtension.modelsSet_iff L_ext _ Γ u).mpr fun _ _ ↦ ?_⟩
      rw [AbstractExtension.models_iff]
      exact Subsingleton.elim _ _

end Saturated

end Papers.arxiv_2608_08755
