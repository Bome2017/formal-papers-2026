module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.GraverBasis
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2610_13556.Defs
public import Papers.arxiv_2610_13556.WeakComposition
public import Papers.arxiv_2610_13556.OrdinaryComposition
public import Papers.arxiv_2610_13556.Presburger

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Transport Model and Integer Proximity Under Repetition

Formalization of the fractional transport LP, ordinary repetition slope $\Lambda(G)$,
**Theorem 4.9(a)** (rationality, computability, and support-size $\le k$ attainment), and the
Cook–Gerards–Schrijver–Tardos proximity bound `\eqref{union:fixed-rounding}` from
Section 4.4 (, lines 1119–1215) of Jiang, Jiang, Li, Wang, and
Zhang (`arXiv:2610.13556`).

## Main declarations

- `Papers.arxiv_2610_13556.realProfile`,
  `Papers.arxiv_2610_13556.fracSourceSet`,
  `Papers.arxiv_2610_13556.IsFracTransport`,
  `Papers.arxiv_2610_13556.fracRepairCost`,
  `Papers.arxiv_2610_13556.ordinaryRepSlope`: fractional source polytope $\mathcal X_G$,
  transport LP, fractional repair cost $\Phi_G$, and ordinary repetition slope $\Lambda(G)$.
- `Papers.arxiv_2610_13556.computeOrdinaryRepSlope`,
  `Papers.arxiv_2610_13556.computeOrdinaryRepSlope_spec`,
  `Papers.arxiv_2610_13556.ordinaryRepSlope_rational`,
  `Papers.arxiv_2610_13556.exists_optimal_fracSource_card_support_le`: rationality, computability,
  and support-size $\le k$ attainment of $\Lambda(G)$ (**Theorem 4.9(a)**).
- `Papers.arxiv_2610_13556.IsIntTransport`,
  `Papers.arxiv_2610_13556.intRepairFeasible`,
  `Papers.arxiv_2610_13556.intRepairCost`,
  `Papers.arxiv_2610_13556.graverProximityBound`,
  `Papers.arxiv_2610_13556.intRepairCost_sub_fracRepairCost_bounds`: integer repair cost $C_G$
  and Cook–Gerards–Schrijver–Tardos Graver proximity bound `\eqref{union:fixed-rounding}`.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - `\eqref{union:fractional-response}`, `\eqref{union:ordinary-slope}`: `fracSourceSet`,
    `IsFracTransport`, `fracRepairCost`, `ordinaryRepSlope`.
  -  (**Theorem 4.9(a)**): `ordinaryRepSlope_rational`,
    `computeOrdinaryRepSlope_spec`, `exists_rational_optimal_fracSource`,
    `exists_optimal_fracSource_card_support_le`.
  - `\eqref{union:fixed-rounding}`: `IsIntTransport`, `intRepairCost`, `graverProximityBound`,
    `intRepairCost_sub_fracRepairCost_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset
open scoped Matrix

private lemma colorable_chromaticNumber_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.Colorable G.chromaticNumber.toNat :=
  have := Fintype.ofFinite V
  colorable_of_chromaticNumber_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)

private lemma sum_fiber_const {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (g : α → β) (h : α → M) (k : β → M) (hconst : ∀ a, h a = k (g a)) :
    ∑ a : α, h a = ∑ b : β, #(univ.filter fun a : α ↦ g a = b) • k b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g) (fun _ _ ↦ mem_univ _)]
  exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_congr rfl fun a ha ↦
    (hconst a).trans (congrArg k (mem_filter.mp ha).2)).trans (Finset.sum_const _)

private lemma card_fin_get_eq_count {β : Type*} [DecidableEq β] (l : List β) (b : β) :
    #(univ.filter fun i : Fin l.length ↦ l[i] = b) = l.count b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [Finset.card_filter, Fin.sum_univ_succ, List.length_cons, List.count_cons,
      beq_iff_eq, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have htail : (∑ i : Fin t.length, if t[i.1] = b then 1 else 0) = t.count b := by
      rw [← ih, Finset.card_filter]; rfl
    rw [htail]; exact Nat.add_comm _ _

private lemma sum_list_map_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]
    rw [sum_list_map_toFinset f t hl.2]

private lemma sum_toList_map {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  simp [sum_list_map_toFinset f s.toList s.nodup_toList]

private lemma exists_partition_of_sum_eq {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (c : β → ℕ) (hsum : ∑ b : β, c b = #s) :
    ∃ f : s → β, ∀ b : β, #(univ.filter fun x : s ↦ f x = b) = c b := by
  classical
  let l : List β := (univ : Finset β).toList.flatMap fun b ↦ List.replicate (c b) b
  have hlen : l.length = #s := by
    simp only [l, List.length_flatMap, List.length_replicate]
    exact (sum_toList_map univ c).trans hsum
  let e : s ≃ Fin l.length := s.equivFin.trans (finCongr hlen.symm)
  refine ⟨fun x ↦ l[e x], fun b ↦ ?_⟩
  rw [Finset.card_equiv e (t := univ.filter fun i : Fin l.length ↦ l[i] = b) (fun _ ↦ by simp),
    card_fin_get_eq_count]
  simp only [l, List.count_flatMap, List.count_replicate, beq_iff_eq, Function.comp_def]
  rw [sum_toList_map univ (fun x ↦ if x = b then c x else 0), Finset.sum_ite_eq' univ b c]
  simp

private lemma eq_zero_of_notMem_pos_filter {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) {i : ι} (hi : i ∉ univ.filter fun j ↦ 0 < x j) : x i = 0 := by
  classical
  exact le_antisymm (not_lt.mp fun hpos ↦ hi (mem_filter.mpr ⟨mem_univ i, hpos⟩)) (hx0 i)

private lemma sum_restrict_pos_filter {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (x : ι → ℝ) (f : ι → M) (hf : ∀ i, x i = 0 → f i = 0) (hx0 : ∀ i, 0 ≤ x i) :
    ∑ i : ι, f i = ∑ u : ↥(univ.filter fun j ↦ 0 < x j), f u.1 := by
  classical
  rw [← Finset.sum_subset (subset_univ _) fun i _ hi ↦ hf i (eq_zero_of_notMem_pos_filter hx0 hi),
    Finset.sum_coe_sort]

private lemma rat_cast_mulVec_eq {m n : Type*} [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (v : n → ℚ) (h : A *ᵥ v = b) :
    A.map (Rat.cast (K := ℝ)) *ᵥ (fun j ↦ (v j : ℝ)) = fun i ↦ (b i : ℝ) :=
  funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrArg (Rat.cast (K := ℝ)) (congrFun h i)

private lemma sum_lin_left {ι : Type*} [Fintype ι] (a c : ℝ) (u v w : ι → ℝ) :
    ∑ i : ι, (a • u + c • v) i * w i = a * ∑ i : ι, u i * w i + c * ∑ i : ι, v i * w i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_lin_right {ι : Type*} [Fintype ι] (a c : ℝ) (w u v : ι → ℝ) :
    ∑ i : ι, w i * (a • u + c • v) i = a * ∑ i : ι, w i * u i + c * ∑ i : ι, w i * v i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Fractional source polytope, transport LP, and ordinary repetition slope -/

section FractionalModel

/-- Real-valued color profile $\mathbf m(w) \in \mathbb R^{\mathrm{Fin}\, k}$ of a word. -/
def realProfile {V : Type*} [Fintype V] {k : ℕ} (w : V → Fin k) : Fin k → ℝ :=
  fun c ↦ (profile w c : ℝ)

/-- The fractional source polytope
$$\mathcal X_G = \left\{\mathbf x \ge \mathbf 0 : \sum_w x_w = 1,\;
  \sum_w x_w \mathbf m(w) \in \mathrm{conv}\mathcal M_k(G)\right\}.$$ -/
def fracSourceSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Set ((V → Fin k) → ℝ) :=
  {x | (∀ w, 0 ≤ x w) ∧ (∑ w : V → Fin k, x w = 1) ∧ (∑ w : V → Fin k, x w • realProfile w) ∈
      convexHull ℝ ((fun p : Fin k → ℕ ↦ fun c : Fin k ↦ (p c : ℝ)) ''
        (feasibleProfilesOf G k : Set (Fin k → ℕ)))}

/-- The fixed integer constraint matrix $A$ of the transport linear program
$\sum_y z_{wy} = x_w$ and $\sum_{w,y} z_{wy}(\mathbf m(y) - \mathbf m(w)) = \mathbf 0$. -/
def transportMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Matrix ((V → Fin k) ⊕ Fin k) ((V → Fin k) × G.Coloring (Fin k)) ℤ :=
  Matrix.of fun r wy ↦ match r with
    | .inl w => if wy.1 = w then 1 else 0
    | .inr c => (profile (wy.2 : V → Fin k) c : ℤ) - (profile wy.1 c : ℤ)

@[simp] lemma transportMatrix_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (w : V → Fin k) (wy : (V → Fin k) × G.Coloring (Fin k)) :
    transportMatrix G k (.inl w) wy = if wy.1 = w then 1 else 0 := rfl

@[simp] lemma transportMatrix_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (c : Fin k) (wy : (V → Fin k) × G.Coloring (Fin k)) :
    transportMatrix G k (.inr c) wy =
      (profile (wy.2 : V → Fin k) c : ℤ) - (profile wy.1 c : ℤ) := rfl

/-- The nonnegative integer Hamming-distance cost vector $\mathbf c$ of the transport LP. -/
def transportCost {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (V → Fin k) × G.Coloring (Fin k) → ℤ := fun wy ↦ (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ)

/-- Feasibility predicate for a real fractional transport plan $z_{wy} \ge 0$ realizing source
proportions `x`. -/
def IsFracTransport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : (V → Fin k) → ℝ) (z : (V → Fin k) × G.Coloring (Fin k) → ℝ) : Prop :=
  (∀ wy, 0 ≤ z wy) ∧ (∀ w : V → Fin k, ∑ y : G.Coloring (Fin k), z (w, y) = x w) ∧
  (∀ c : Fin k, ∑ wy : (V → Fin k) × G.Coloring (Fin k),
    z wy * ((profile (wy.2 : V → Fin k) c : ℝ) - (profile wy.1 c : ℝ)) = 0)

/-- The fractional repair cost $\Phi_G(\mathbf x)$ defined by the linear program
`\eqref{union:fractional-response}`. -/
noncomputable def fracRepairCost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (x : (V → Fin k) → ℝ) : ℝ := sInf {v : ℝ | ∃ z, IsFracTransport G k x z ∧
    v = ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy}

/-- The ordinary repetition slope
$\Lambda(G) = \sup_{\mathbf x \in \mathcal X_G} \Phi_G(\mathbf x)$ for $k = \chi(G)$. -/
noncomputable def ordinaryRepSlope {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact sSup (fracRepairCost G G.chromaticNumber.toNat '' fracSourceSet G G.chromaticNumber.toNat)

lemma ordinaryRepSlope_eq_sSup {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ordinaryRepSlope G = sSup (fracRepairCost G G.chromaticNumber.toNat ''
      fracSourceSet G G.chromaticNumber.toNat) := by
  classical
  exact Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› ▸ rfl

private lemma bddBelow_fracRepairCost_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℝ) :
    BddBelow {v : ℝ | ∃ z, IsFracTransport G k x z ∧
      v = ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy} :=
  ⟨0, by rintro _ ⟨_, hz, rfl⟩; exact Finset.sum_nonneg fun wy _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hz.1 wy)⟩

lemma isFracTransport_iff_isPrimalFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℝ) (z : (V → Fin k) × G.Coloring (Fin k) → ℝ) :
    IsFracTransport G k x z ↔
      LinearProgramming.IsPrimalFeasible ((transportMatrix G k).map Int.cast) (Sum.elim x 0) z := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨hz0, hrow, hcol⟩ ↦ ⟨funext fun r ↦ ?_, hz0⟩,
    fun ⟨hAx, hz0⟩ ↦ ⟨hz0, fun w ↦ ?_, fun c ↦ ?_⟩⟩
  · rcases r with w | c
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transportMatrix_inl, Sum.elim_inl,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_one,
        Int.cast_zero]
      rw [Finset.sum_comm]; simp [hrow w]
    · simpa [Matrix.mulVec, dotProduct, mul_comm] using hcol c
  · have h := congrFun hAx (.inl w)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transportMatrix_inl, Sum.elim_inl,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_one,
      Int.cast_zero] at h
    rw [Finset.sum_comm] at h; simpa using h
  · simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAx (.inr c)

lemma exists_isFracTransport_of_nonneg_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℝ} (hx0 : ∀ w, 0 ≤ x w)
    {lam : G.Coloring (Fin k) → ℝ} (hlam0 : ∀ y, 0 ≤ lam y) (hsum : ∑ y, lam y = ∑ w, x w)
    (hprof : ∑ y : G.Coloring (Fin k), lam y • realProfile (y : V → Fin k) =
      ∑ w : V → Fin k, x w • realProfile w) : ∃ z, IsFracTransport G k x z := by
  by_cases hS : ∑ w, x w = 0
  · exact ⟨0, fun _ ↦ le_rfl, fun w ↦ by
      simp [(Finset.sum_eq_zero_iff_of_nonneg fun w' _ ↦ hx0 w').mp hS w (mem_univ w)],
      fun _ ↦ by simp⟩
  · have hS_pos : 0 < ∑ w, x w := lt_of_le_of_ne (Finset.sum_nonneg fun w _ ↦ hx0 w) (Ne.symm hS)
    refine ⟨fun wy ↦ x wy.1 * lam wy.2 / (∑ w, x w),
      fun wy ↦ div_nonneg (mul_nonneg (hx0 wy.1) (hlam0 wy.2)) hS_pos.le, fun w ↦ ?_, fun c ↦ ?_⟩
    · simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_inv_cancel_right₀ hS_pos.ne']
    · rw [Fintype.sum_prod_type]
      have ha : (∑ w, ∑ y : G.Coloring (Fin k),
          (x w * lam y / (∑ w', x w')) * (profile (y : V → Fin k) c : ℝ)) =
          ∑ y : G.Coloring (Fin k), lam y * (profile (y : V → Fin k) c : ℝ) := by
        rw [Finset.sum_comm]; simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by field_simp [hS_pos.ne']
      have hb : (∑ w, ∑ y : G.Coloring (Fin k),
          (x w * lam y / (∑ w', x w')) * (profile w c : ℝ)) = ∑ w, x w * (profile w c : ℝ) := by
        simp only [div_eq_mul_inv]
        have h1 : ∀ w, (∑ y : G.Coloring (Fin k),
            x w * lam y * (∑ w', x w')⁻¹ * (profile w c : ℝ)) =
            x w * (profile w c : ℝ) * ((∑ y : G.Coloring (Fin k), lam y) * (∑ w', x w')⁻¹) :=
          fun w ↦ by
            have hrew : ∀ y : G.Coloring (Fin k),
                x w * lam y * (∑ w', x w')⁻¹ * (profile w c : ℝ) =
                (x w * (profile w c : ℝ) * (∑ w', x w')⁻¹) * lam y := fun y ↦ by ring
            simp only [hrew, ← Finset.mul_sum]; ring
        simp only [h1, hsum, mul_inv_cancel₀ hS_pos.ne', mul_one]
      have hc := congrFun hprof c
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        realProfile] at hc ⊢
      linarith

private lemma mem_convexHull_feasibleProfiles_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (v : Fin k → ℝ) :
    v ∈ convexHull ℝ ((fun p : Fin k → ℕ ↦ fun c : Fin k ↦ (p c : ℝ)) ''
        (feasibleProfilesOf G k : Set (Fin k → ℕ))) ↔
      ∃ lam : G.Coloring (Fin k) → ℝ, (∀ y, 0 ≤ lam y) ∧ (∑ y, lam y = 1) ∧
        ∑ y : G.Coloring (Fin k), lam y • realProfile (y : V → Fin k) = v := by
  classical
  rw [mem_convexHull_iff_exists_fintype]; constructor
  · rintro ⟨ι, _, w', p', hw'0, hw'sum, hp', heq⟩
    choose ys hys using fun i : ι ↦
      let ⟨p, hp, hp_eq⟩ := hp' i; let ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
      (⟨y, funext fun c ↦ by dsimp [realProfile]; rw [hy, ← hp_eq]⟩ :
        ∃ y : G.Coloring (Fin k), realProfile (y : V → Fin k) = p' i)
    refine ⟨fun y ↦ ∑ i ∈ univ.filter (fun i ↦ ys i = y), w' i,
      fun _ ↦ Finset.sum_nonneg fun i _ ↦ hw'0 i,
      (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := ys)
        (fun _ _ ↦ mem_univ _) w').trans hw'sum, funext fun c ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ y : G.Coloring (Fin k),
        (∑ i ∈ univ.filter (fun i ↦ ys i = y), w' i) * realProfile (y : V → Fin k) c) =
        ∑ y : G.Coloring (Fin k), ∑ i ∈ univ.filter (fun i ↦ ys i = y), w' i * p' i c :=
      Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).trans
        (Finset.sum_congr rfl fun i hi ↦ by rw [← (mem_filter.mp hi).2, hys i])
    rw [hsplit]
    exact (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := ys)
      (fun _ _ ↦ mem_univ _) (fun i ↦ w' i * p' i c)).trans
      (by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq c)
  · rintro ⟨lam, hlam0, hlamsum, heq⟩; let e := Fintype.equivFin (G.Coloring (Fin k))
    exact ⟨Fin (Fintype.card (G.Coloring (Fin k))), inferInstance, fun i ↦ lam (e.symm i),
      fun i ↦ realProfile (e.symm i : V → Fin k), fun i ↦ hlam0 _,
      (Equiv.sum_comp e.symm lam).trans hlamsum,
      fun i ↦ ⟨profile (e.symm i), (mem_feasibleProfilesOf_iff G k _).mpr ⟨_, rfl⟩, rfl⟩,
      (Equiv.sum_comp e.symm fun y ↦ lam y • realProfile (y : V → Fin k)).trans heq⟩

private lemma rat_pair_mem_fracSourceSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℚ} {lam : G.Coloring (Fin k) → ℚ}
    (hx0 : ∀ w, 0 ≤ x w) (hxsum : ∑ w, x w = 1) (hlam0 : ∀ y, 0 ≤ lam y)
    (hlamsum : ∑ y, lam y = 1)
    (hprof : ∑ y : G.Coloring (Fin k), (lam y : ℝ) • realProfile (y : V → Fin k) =
      ∑ w : V → Fin k, (x w : ℝ) • realProfile w) : (fun w ↦ (x w : ℝ)) ∈ fracSourceSet G k :=
  ⟨fun w ↦ Rat.cast_nonneg.mpr (hx0 w), by dsimp; exact_mod_cast hxsum,
    (mem_convexHull_feasibleProfiles_iff G k _).mpr ⟨fun y ↦ (lam y : ℝ),
      fun y ↦ Rat.cast_nonneg.mpr (hlam0 y), by dsimp; exact_mod_cast hlamsum, hprof⟩⟩

/-- Feasibility of the fractional transport LP at a nonnegative normalized vector `x` characterizes
membership `x ∈ fracSourceSet G k`. -/
theorem exists_isFracTransport_iff_mem_fracSourceSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℝ}
    (hx0 : ∀ w, 0 ≤ x w) (hxsum : ∑ w : V → Fin k, x w = 1) :
    (∃ z, IsFracTransport G k x z) ↔ x ∈ fracSourceSet G k := by
  rw [fracSourceSet, Set.mem_ofPred_eq, mem_convexHull_feasibleProfiles_iff]
  refine ⟨?_, fun ⟨_, _, lam, hlam0, hlamsum, heq⟩ ↦
    exists_isFracTransport_of_nonneg_of_eq G k hx0 hlam0 (by rw [hlamsum, hxsum]) heq⟩
  rintro ⟨z, hz0, hrow, hcol⟩
  refine ⟨hx0, hxsum, fun y ↦ ∑ w, z (w, y), fun y ↦ Finset.sum_nonneg fun w _ ↦ hz0 (w, y),
    by rw [Finset.sum_comm]; simp [hrow, hxsum], funext fun c ↦ ?_⟩
  have hc0 := hcol c; simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib] at hc0
  rw [Finset.sum_comm] at hc0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realProfile, ← hrow,
    Finset.sum_mul] at hc0 ⊢
  linarith

private lemma mem_fracSourceSet_iff_isFracTransport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x : (V → Fin k) → ℝ} (hx : x ∈ fracSourceSet G k) :
    ∃ z, IsFracTransport G k x z :=
  (exists_isFracTransport_iff_mem_fracSourceSet G k hx.1 hx.2.1).mpr hx

/-- Strong LP duality for `fracRepairCost G k x`. -/
theorem exists_isFracTransport_optimal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℝ} (hfeas : ∃ z, IsFracTransport G k x z) :
    ∃ (z : (V → Fin k) × G.Coloring (Fin k) → ℝ) (u : (V → Fin k) ⊕ Fin k → ℝ),
      IsFracTransport G k x z ∧
      LinearProgramming.IsDualFeasible ((transportMatrix G k).map Int.cast)
        (fun wy ↦ (transportCost G k wy : ℝ)) u ∧
      (∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy) = fracRepairCost G k x ∧
      (∑ w : V → Fin k, x w * u (.inl w)) = fracRepairCost G k x := by
  let c : (V → Fin k) × G.Coloring (Fin k) → ℝ := fun wy ↦ (transportCost G k wy : ℝ)
  obtain ⟨z, u, hz_opt, hu_opt, heq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      (A := (transportMatrix G k).map Int.cast) (b := Sum.elim x 0) (c := c)
      (let ⟨z, hz⟩ := hfeas; ⟨z, (isFracTransport_iff_isPrimalFeasible G k x z).mp hz⟩)
      ⟨0, fun wy ↦ by simp [c, transportCost]⟩
  obtain ⟨hz_pf, hz_le⟩ := LinearProgramming.isPrimalOptimal_iff.mp hz_opt
  have hz_tr := (isFracTransport_iff_isPrimalFeasible G k x z).mpr hz_pf
  have hsInf : fracRepairCost G k x = c ⬝ᵥ z :=
    le_antisymm (csInf_le (bddBelow_fracRepairCost_set G k x) ⟨z, hz_tr, rfl⟩)
      (le_csInf ⟨c ⬝ᵥ z, ⟨z, hz_tr, rfl⟩⟩ fun _ ⟨z', hz', h⟩ ↦
        h ▸ hz_le z' ((isFracTransport_iff_isPrimalFeasible G k x z').mp hz'))
  refine ⟨z, u, hz_tr, (LinearProgramming.isDualOptimal_iff.mp hu_opt).1, hsInf.symm, ?_⟩
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero] at heq
  rw [hsInf]; exact heq.symm

lemma fracRepairCost_le_of_isFracTransport {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x : (V → Fin k) → ℝ}
    {z : (V → Fin k) × G.Coloring (Fin k) → ℝ} (hz : IsFracTransport G k x z) :
    fracRepairCost G k x ≤ ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy :=
  csInf_le (bddBelow_fracRepairCost_set G k x) ⟨z, hz, rfl⟩

lemma dual_le_fracRepairCost {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x : (V → Fin k) → ℝ}
    (hfeas : ∃ z, IsFracTransport G k x z) {u : (V → Fin k) ⊕ Fin k → ℝ}
    (hu : LinearProgramming.IsDualFeasible ((transportMatrix G k).map Int.cast)
      (fun wy ↦ (transportCost G k wy : ℝ)) u) :
    ∑ w : V → Fin k, x w * u (.inl w) ≤ fracRepairCost G k x := by
  obtain ⟨z, _, hz_tr, _, hcz, _⟩ := exists_isFracTransport_optimal G k hfeas
  rw [← hcz]
  simpa [transportCost, dotProduct, Fintype.sum_sum_type] using
    LinearProgramming.weak_duality ((isFracTransport_iff_isPrimalFeasible G k x z).mp hz_tr) hu

lemma fracRepairCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℝ) : 0 ≤ fracRepairCost G k x :=
  Real.sInf_nonneg fun _ ⟨_, hz, h⟩ ↦ h ▸ Finset.sum_nonneg fun wy _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hz.1 wy)

lemma fracRepairCost_le_card_mul_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℝ} (hfeas : ∃ z, IsFracTransport G k x z) :
    fracRepairCost G k x ≤ (Fintype.card V : ℝ) * ∑ w : V → Fin k, x w := by
  obtain ⟨z, hz⟩ := hfeas
  calc fracRepairCost G k x ≤ ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy :=
        fracRepairCost_le_of_isFracTransport hz
    _ ≤ ∑ wy, (Fintype.card V : ℝ) * z wy := Finset.sum_le_sum fun wy _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hammingDist_le_card_fintype) (hz.1 wy)
    _ = (Fintype.card V : ℝ) * ∑ w : V → Fin k, x w := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ hz.2.1 w)

/-- Positive scalar homogeneity of $\Phi_G(\mathbf x)$. -/
lemma fracRepairCost_smul_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {a : ℝ} (ha : 0 < a) (x : (V → Fin k) → ℝ) :
    fracRepairCost G k (a • x) = a * fracRepairCost G k x := by
  let S : Set ℝ := {v : ℝ | ∃ z, IsFracTransport G k x z ∧
    v = ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy}
  have hscale : ∀ (s : ℝ) {u : (V → Fin k) → ℝ} {z : (V → Fin k) × G.Coloring (Fin k) → ℝ},
      0 ≤ s → IsFracTransport G k u z → IsFracTransport G k (s • u) (fun wy ↦ s * z wy) :=
    fun s _ _ hs0 hz ↦ ⟨fun wy ↦ mul_nonneg hs0 (hz.1 wy),
      fun w ↦ by simp [← Finset.mul_sum, hz.2.1 w], fun c ↦ by
        have h := congrArg (s * ·) (hz.2.2 c); rw [mul_zero, Finset.mul_sum] at h
        exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h⟩
  have hset : {v : ℝ | ∃ z, IsFracTransport G k (a • x) z ∧
      v = ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy} = (fun v ↦ a * v) '' S := by
    ext v; dsimp [S]; simp only [Set.mem_image]; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := hscale a⁻¹ (inv_nonneg.mpr ha.le) hz; rw [inv_smul_smul₀ ha.ne'] at hz'
      refine ⟨_, ⟨_, hz', rfl⟩, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [ha.ne']
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨_, hscale a ha.le hz, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change sInf _ = a * sInf S; rw [hset]; by_cases hS : S.Nonempty
  · have hbdd : BddBelow ((fun v ↦ a * v) '' S) := ⟨0, by
      rintro _ ⟨_, ⟨_, hz, rfl⟩, rfl⟩
      exact mul_nonneg ha.le (Finset.sum_nonneg fun wy _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hz.1 wy))⟩
    refine le_antisymm ((div_le_iff₀' ha).mp (le_csInf hS fun v hv ↦ (div_le_iff₀' ha).mpr
      (csInf_le hbdd ⟨v, hv, rfl⟩))) (le_csInf (hS.image _) ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_fracRepairCost_set G k x) hv) ha.le
  · rw [Set.not_nonempty_iff_eq_empty] at hS; simp [hS]

/-- Convexity of $\Phi_G(\mathbf x)$ on feasible vectors. -/
lemma fracRepairCost_convex_comb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (xs : ι → (V → Fin k) → ℝ) (hθ0 : ∀ i, 0 ≤ θ i)
    (hfeas : ∀ i, ∃ z, IsFracTransport G k (xs i) z) :
    fracRepairCost G k (∑ i, θ i • xs i) ≤ ∑ i, θ i * fracRepairCost G k (xs i) := by
  choose zs hzs using hfeas
  have hcomb_feas : IsFracTransport G k (∑ i, θ i • xs i) (fun wy ↦ ∑ i, θ i * zs i wy) := by
    refine ⟨fun wy ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ0 i) ((hzs i).1 wy),
      fun w ↦ ?_, fun c ↦ ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, (hzs i).2.1 w]
    · simp only [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h := congrArg (θ i * ·) ((hzs i).2.2 c); rw [mul_zero, Finset.mul_sum] at h
      exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h
  obtain ⟨_, u, _, hu_dual, _, hu_eq⟩ := exists_isFracTransport_optimal G k ⟨_, hcomb_feas⟩
  rw [← hu_eq]
  have hrew : (∑ w : V → Fin k, (∑ i, θ i • xs i) w * u (.inl w)) =
      ∑ i, θ i * ∑ w : V → Fin k, xs i w * u (.inl w) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (dual_le_fracRepairCost ⟨zs i, hzs i⟩ hu_dual) (hθ0 i)

lemma fracSourceSet_nonempty_of_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) : (fracSourceSet G k).Nonempty := by
  obtain ⟨y₀⟩ := hc; let x₀ : (V → Fin k) → ℝ := Pi.single (y₀ : V → Fin k) 1
  have hz : IsFracTransport G k x₀ (Pi.single ((y₀ : V → Fin k), y₀) 1) := by
    refine ⟨fun _ ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, fun w ↦ ?_,
      fun _ ↦ by simp [Pi.single_apply]⟩
    dsimp [x₀]; simp only [Pi.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single y₀ (fun _ _ hy ↦ by simp [hy]) (fun h ↦ False.elim (h (mem_univ y₀)))]
    simp
  exact ⟨x₀, (exists_isFracTransport_iff_mem_fracSourceSet G k
    (fun _ ↦ by dsimp [x₀]; simp only [Pi.single_apply]; split_ifs <;> norm_num)
    (by simp [x₀])).mp ⟨_, hz⟩⟩

lemma bddAbove_fracRepairCost_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : BddAbove (fracRepairCost G k '' fracSourceSet G k) :=
  ⟨(Fintype.card V : ℝ), fun _ ⟨x, hx, h⟩ ↦ h ▸
    (fracRepairCost_le_card_mul_sum G k (mem_fracSourceSet_iff_isFracTransport hx)).trans
      (by rw [hx.2.1, mul_one])⟩

lemma ordinaryRepSlope_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ ordinaryRepSlope G := by
  classical
  rw [ordinaryRepSlope_eq_sSup]
  by_cases hne : (fracRepairCost G G.chromaticNumber.toNat ''
      fracSourceSet G G.chromaticNumber.toNat).Nonempty
  · obtain ⟨_, x, hx, rfl⟩ := hne; exact (fracRepairCost_nonneg G _ x).trans
      (le_csSup (bddAbove_fracRepairCost_image G _) ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne, Real.sSup_empty]

private lemma sSup_fracRepairCost_eq_zero_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    sSup (fracRepairCost G k '' fracSourceSet G k) = 0 := by
  by_cases hne : (fracRepairCost G k '' fracSourceSet G k).Nonempty
  · refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; obtain ⟨z, hz⟩ := mem_fracSourceSet_iff_isFracTransport hx
      exact (fracRepairCost_le_of_isFracTransport hz).trans_eq (Finset.sum_eq_zero fun wy _ ↦ by
        simp [show hammingDist wy.1 (wy.2 : V → Fin k) = 0 from
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ↦ isEmptyElim v)])
    · obtain ⟨_, x, hx, rfl⟩ := hne; exact (fracRepairCost_nonneg G k x).trans
        (le_csSup (bddAbove_fracRepairCost_image G k) ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne, Real.sSup_empty]

lemma ordinaryRepSlope_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : ordinaryRepSlope G = 0 := by
  classical
  rw [ordinaryRepSlope_eq_sSup]; exact sSup_fracRepairCost_eq_zero_of_isEmpty G _

end FractionalModel

/-! ### Standard-form rational vertex enumeration and Theorem 4.9(a) -/

section Theorem49a

/-- Equivalence `Fin r ≃ s` from a cardinality proof `#s = r`. -/
noncomputable def finsetEquivFin {α : Type*} {s : Finset α} {r : ℕ} (hs : #s = r) : Fin r ≃ s :=
  (s.equivFin.trans (finCongr hs)).symm

/-- Candidate basic feasible solutions of a standard-form rational system `A *ᵥ v = b, v ≥ 0`
obtained by inverting nonsingular square submatrices `A_{I, J}`. -/
noncomputable def stdCandidateVertices {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ) : List (n → ℚ) :=
  (List.range (min (Fintype.card m) (Fintype.card n) + 1)).flatMap fun r ↦
    (((Finset.univ : Finset m).powersetCard r).attach.toList).flatMap
      fun I : {I : Finset m // I ∈ (Finset.univ : Finset m).powersetCard r} ↦
      (((Finset.univ : Finset n).powersetCard r).attach.toList).filterMap
        fun J : {J : Finset n // J ∈ (Finset.univ : Finset n).powersetCard r} ↦
        let eI : Fin r ≃ I.1 := finsetEquivFin (Finset.mem_powersetCard.mp I.2).2
        let eJ : Fin r ≃ J.1 := finsetEquivFin (Finset.mem_powersetCard.mp J.2).2
        let A_IJ : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j ↦ A (eI i).1 (eJ j).1
        if A_IJ.det = 0 then none else
          let vJ : Fin r → ℚ := A_IJ⁻¹ *ᵥ fun i ↦ b (eI i).1
          let v : n → ℚ := fun j ↦ if hj : j ∈ J.1 then vJ (eJ.symm ⟨j, hj⟩) else 0
          if A *ᵥ v = b ∧ ∀ j : n, 0 ≤ v j then some v else none

lemma mem_stdCandidateVertices_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ) (v : n → ℚ) :
    v ∈ stdCandidateVertices A b ↔
      ∃ (r : ℕ) (I : Finset m) (J : Finset n) (hI : #I = r) (hJ : #J = r),
        let eI : Fin r ≃ I := finsetEquivFin hI; let eJ : Fin r ≃ J := finsetEquivFin hJ
        let A_IJ : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j ↦ A (eI i).1 (eJ j).1
        let b_I : Fin r → ℚ := fun i ↦ b (eI i).1; A_IJ.det ≠ 0 ∧
        v = (fun j ↦ if hj : j ∈ J then (A_IJ⁻¹ *ᵥ b_I) (eJ.symm ⟨j, hj⟩) else 0) ∧
        A *ᵥ v = b ∧ ∀ j : n, 0 ≤ v j := by
  simp only [stdCandidateVertices, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨r, _, ⟨I, hI⟩, ⟨J, hJ⟩, hv⟩
    split_ifs at hv with hdet hfeas; simp only [Option.some.injEq] at hv
    exact ⟨r, I, J, (Finset.mem_powersetCard.mp hI).2, (Finset.mem_powersetCard.mp hJ).2,
      hdet, hv.symm, hv ▸ hfeas.1, hv ▸ hfeas.2⟩
  · rintro ⟨r, I, J, hI, hJ, hdet, rfl, hAx, hv0⟩
    exact ⟨r, Nat.lt_succ_of_le (le_min (hI ▸ Finset.card_le_univ I) (hJ ▸ Finset.card_le_univ J)),
      ⟨I, Finset.mem_powersetCard.mpr ⟨subset_univ I, hI⟩⟩,
      ⟨J, Finset.mem_powersetCard.mpr ⟨subset_univ J, hJ⟩⟩, by simp [hdet, hAx, hv0]⟩

attribute [irreducible] stdCandidateVertices

private lemma le_or_le_of_convex_le {a b x u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ a * u + b * v) : x ≤ u ∨ x ≤ v := by
  rcases le_total u v with hle | hge
  · refine Or.inr ?_
    have h1 : a * u + b * v ≤ (a + b) * v := by nlinarith
    rw [hab, one_mul] at h1
    linarith
  · refine Or.inl ?_
    have h1 : a * u + b * v ≤ (a + b) * u := by nlinarith
    rw [hab, one_mul] at h1
    linarith

private lemma exists_nonsing_rows_of_col_li {m n K : Type*} [Finite m] [Field K]
    (A : Matrix m n K) (J : Finset n)
    (hli : LinearIndependent K (fun j : J ↦ fun i : m ↦ A i j.1)) :
    ∃ (I : Finset m) (hI : #I = #J), (Matrix.of fun (i : Fin (#J)) (j : Fin (#J)) ↦
        A ((finsetEquivFin hI i).1) ((finsetEquivFin (rfl : #J = #J) j).1)).det ≠ 0 := by
  classical
  let eJ : Fin (#J) ≃ J := finsetEquivFin rfl
  let B : Matrix m (Fin (#J)) K := Matrix.of fun i j ↦ A i (eJ j).1
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    exact funext (Fintype.linearIndependent_iff.mp (hli.comp eJ eJ.injective) c (funext fun i ↦ by
      simpa [B, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i))
  let rows : m → (Fin (#J) → K) := fun i j ↦ B i j
  have hspan : Submodule.span K (Set.range rows) = ⊤ := by
    by_contra hne
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range rows))
    have hW'_ne : W' ≠ ⊥ := fun hb ↦ hne (by
      have h1 := hW'.codisjoint.eq_top
      rw [hb, sup_bot_eq] at h1
      exact h1)
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz_ne
    let projW : (Fin (#J) → K) →ₗ[K] W' :=
      LinearMap.linearProjOfIsCompl (Submodule.span K (Set.range rows)) W'.subtype
        Subtype.val_injective (by rw [Submodule.range_subtype]; exact hW'.symm)
    let φ : (Fin (#J) → K) →ₗ[K] K := (LinearMap.proj j₀).comp (W'.subtype.comp projW)
    have hc0 : (fun j : Fin (#J) ↦ φ (Pi.single j 1)) = 0 := hB_inj (funext fun i ↦ by
      have h0 : φ (rows i) = 0 := by
        have hp0 : projW (rows i) = 0 :=
          LinearMap.linearProjOfIsCompl_apply_right' (Submodule.span K (Set.range rows))
            W'.subtype Subtype.val_injective (by rw [Submodule.range_subtype]; exact hW'.symm)
            (rows i) (Submodule.subset_span ⟨i, rfl⟩)
        dsimp [φ]
        rw [hp0]
        simp
      rw [show rows i = ∑ j, B i j • Pi.single j (1 : K) by
        ext j; simp [rows, Pi.single_apply, apply_ite], map_sum] at h0
      simpa [Matrix.mulVec, dotProduct] using h0)
    have hφz : φ z = z j₀ := by
      have hpz : projW z = ⟨z, hz_mem⟩ :=
        LinearMap.linearProjOfIsCompl_apply_left (Submodule.span K (Set.range rows))
          W'.subtype Subtype.val_injective (by rw [Submodule.range_subtype]; exact hW'.symm)
          ⟨z, hz_mem⟩
      dsimp [φ]
      rw [hpz]
    conv_lhs at hφz =>
      rw [show z = ∑ j, z j • Pi.single j (1 : K) by ext j; simp [Pi.single_apply, apply_ite]]
    rw [map_sum] at hφz
    simp only [map_smul, fun j ↦ congrFun hc0 j, smul_zero, Finset.sum_const_zero,
      Pi.zero_apply] at hφz
    exact hj₀ hφz.symm
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent K (Set.range rows)
  have : Fintype S :=
    @Fintype.ofFinite S (Set.Finite.to_subtype ((Set.finite_range rows).subset hS_sub))
  have hS_card : Fintype.card S = #J := by
    simpa [Module.finrank_pi] using
      (Module.finrank_eq_card_basis
        (Module.Basis.mk hS_li (by rw [Subtype.range_coe, hS_span, hspan]))).symm
  choose idx hidx_eq using fun x : S ↦ hS_sub x.2
  have hidx_inj : Function.Injective idx :=
    fun x₁ x₂ h ↦ Subtype.ext ((hidx_eq x₁).symm.trans ((congrArg rows h).trans (hidx_eq x₂)))
  let I : Finset m := univ.image idx
  have hI_card : #I = #J := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hS_card]
  let eI : Fin (#J) ≃ I := finsetEquivFin hI_card
  let A_IJ : Matrix (Fin (#J)) (Fin (#J)) K := Matrix.of fun i j ↦ A (eI i).1 (eJ j).1
  refine ⟨I, hI_card, fun hdet ↦ ?_⟩
  obtain ⟨c, hc_ne, hc_mul⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := A_IJᵀ)).mpr (by rwa [Matrix.det_transpose])
  let eSI : S ≃ Fin (#J) := (Equiv.ofBijective
    (fun x : S ↦ (⟨idx x, Finset.mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩ : I))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hidx_inj (congrArg Subtype.val h), by simp [hS_card, hI_card]⟩)).trans eI.symm
  have hli_S : LinearIndependent K (fun x : S ↦ fun j : Fin (#J) ↦ A_IJ (eSI x) j) := by
    have heq_fn : (fun x : S ↦ fun j : Fin (#J) ↦ A_IJ (eSI x) j) = (fun x : S ↦ x.1) := by
      ext x j
      have hv : (eI (eSI x)).1 = idx x := by dsimp [eSI]; simp
      dsimp [A_IJ]
      rw [hv]
      exact congrFun (hidx_eq x) j
    rwa [heq_fn]
  have hli_I : LinearIndependent K (fun i : Fin (#J) ↦ fun j : Fin (#J) ↦ A_IJ i j) :=
    (linearIndependent_equiv eSI).mp hli_S
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli_I c (funext fun j ↦ by
    simpa [A_IJ, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc_mul j)))

private lemma pos_step_shrinks_support {ι : Type*} [Fintype ι]
    (x d : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hd_out : ∀ i, x i = 0 → d i = 0) (hneg : ∃ i, d i < 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, 0 ≤ (x + ε • d) i) ∧
      #(univ.filter fun i ↦ 0 < (x + ε • d) i) < #(univ.filter fun i ↦ 0 < x i) := by
  classical
  let S : Finset ι := univ.filter fun i ↦ 0 < x i
  have hmemS : ∀ i, d i < 0 → i ∈ S := fun i hlt ↦ mem_filter.mpr ⟨mem_univ i,
    lt_of_le_of_ne (hx0 i) fun h ↦ by have := hd_out i h.symm; linarith⟩
  obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image (S.filter fun i ↦ d i < 0)
    (fun i ↦ x i / (-d i)) (let ⟨i, hi⟩ := hneg; ⟨i, mem_filter.mpr ⟨hmemS i hi, hi⟩⟩)
  let ε : ℝ := x i₀ / (-d i₀)
  have hε_pos : 0 < ε :=
    div_pos (mem_filter.mp (mem_filter.mp hi₀).1).2 (neg_pos.mpr (mem_filter.mp hi₀).2)
  refine ⟨ε, hε_pos, fun i ↦ ?_, lt_of_le_of_lt
    (Finset.card_le_card fun i hi ↦ mem_erase.mpr ⟨fun heq ↦ ?_, ?_⟩)
    (Finset.card_erase_lt_of_mem (mem_filter.mp hi₀).1)⟩
  · by_cases hi : i ∈ S
    · rcases lt_or_ge (d i) 0 with hlt | hge
      · have hm := mul_le_mul_of_nonneg_right (hi₀_min i (mem_filter.mpr ⟨hi, hlt⟩))
          (neg_pos.mpr hlt).le; rw [div_mul_cancel₀ _ (neg_pos.mpr hlt).ne'] at hm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ε] at *; linarith
      · exact add_nonneg (hx0 i) (mul_nonneg hε_pos.le hge)
    · have hxi := eq_zero_of_notMem_pos_filter hx0 hi; simp [hxi, hd_out i hxi]
  · have hp := (mem_filter.mp hi).2; simp only [heq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ε] at hp; field_simp [(mem_filter.mp hi₀).2.ne] at hp; linarith
  · by_contra hnot; have hxi := eq_zero_of_notMem_pos_filter hx0 hnot
    have hp := (mem_filter.mp hi).2; simp [hxi, hd_out i hxi] at hp

private lemma exists_conv_comb_smaller_support {ι : Type*} [Fintype ι]
    (x δ : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hδ_out : ∀ i, x i = 0 → δ i = 0)
    (hpos : ∃ i, 0 < δ i) (hneg : ∃ i, δ i < 0) :
    ∃ (εp εm : ℝ), 0 < εp ∧ 0 < εm ∧ (∀ i, 0 ≤ (x + εp • δ) i) ∧ (∀ i, 0 ≤ (x + (-εm) • δ) i) ∧
      #(univ.filter fun i ↦ 0 < (x + εp • δ) i) < #(univ.filter fun i ↦ 0 < x i) ∧
      #(univ.filter fun i ↦ 0 < (x + (-εm) • δ) i) < #(univ.filter fun i ↦ 0 < x i) ∧
      x = (εm / (εp + εm)) • (x + εp • δ) + (εp / (εp + εm)) • (x + (-εm) • δ) := by
  obtain ⟨εp, hεp_pos, hplus0, hlt_plus⟩ := pos_step_shrinks_support x δ hx0 hδ_out hneg
  obtain ⟨εm, hεm_pos, hminus0, hlt_minus⟩ := pos_step_shrinks_support x (-δ) hx0
    (fun i h ↦ by simp [hδ_out i h]) (let ⟨i, hi⟩ := hpos; ⟨i, neg_lt_zero.mpr hi⟩)
  simp only [smul_neg, ← neg_smul] at hminus0 hlt_minus
  refine ⟨εp, εm, hεp_pos, hεm_pos, hplus0, hminus0, hlt_plus, hlt_minus, funext fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(by linarith : εp + εm ≠ 0)]
  ring

/-- **Standard-form convex-maximum vertex theorem**: on any bounded standard-form rational
polyhedron `{v ≥ 0 | A *ᵥ v = b}`, any convex real function `f` is bounded above by its maximum
on `stdCandidateVertices A b`. -/
theorem stdForm_convex_le_max_vertices {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (hnoray : ∀ w : n → ℝ, A.map Rat.cast *ᵥ w = 0 → (∀ j, 0 ≤ w j) → w = 0) (f : (n → ℝ) → ℝ)
    (hf_conv : ∀ (a c : ℝ) (u v : n → ℝ), 0 ≤ a → 0 ≤ c → a + c = 1 →
      f (a • u + c • v) ≤ a * f u + c * f v)
    (U : ℝ) (hU : ∀ v ∈ stdCandidateVertices A b, f (fun j ↦ (v j : ℝ)) ≤ U)
    {v : n → ℝ} (hv_eq : A.map Rat.cast *ᵥ v = fun i ↦ (b i : ℝ)) (hv0 : ∀ j, 0 ≤ v j) :
    f v ≤ U := by
  let AR : Matrix m n ℝ := A.map Rat.cast; let bR : m → ℝ := fun i ↦ (b i : ℝ)
  suffices h : ∀ (k : ℕ) (x : n → ℝ), AR *ᵥ x = bR → (∀ j, 0 ≤ x j) →
      #(univ.filter fun j ↦ 0 < x j) ≤ k → f x ≤ U from
    h (Fintype.card n) v hv_eq hv0 (Finset.card_le_univ _)
  intro k; induction k with
  | zero =>
    intro x hx_eq hx0 hk
    have hx_zero : x = 0 := funext fun j ↦ eq_zero_of_notMem_pos_filter hx0 fun hmem ↦ by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)] at hmem; exact notMem_empty j hmem
    have h0 : f (fun _ ↦ (0 : ℝ)) ≤ U := by
      simpa using hU 0 ((mem_stdCandidateVertices_iff A b 0).mpr
        ⟨0, ∅, ∅, Finset.card_empty, Finset.card_empty, by simp, by ext j; simp,
          funext fun i ↦ by
            have hi := congrFun hx_eq i; rw [hx_zero, Matrix.mulVec_zero] at hi
            simp [Rat.cast_eq_zero.mp hi.symm], fun _ ↦ le_rfl⟩)
    rw [hx_zero]
    exact h0
  | succ k ih =>
    intro x hx_eq hx0 hk; let J : Finset n := univ.filter fun j ↦ 0 < x j
    by_cases hli : LinearIndependent ℝ (fun j : J ↦ fun i : m ↦ AR i j.1)
    · obtain ⟨I, hI, hdetR⟩ := exists_nonsing_rows_of_col_li AR J hli
      let r := #J; let eI : Fin r ≃ I := finsetEquivFin hI; let eJ : Fin r ≃ J := finsetEquivFin rfl
      let A_IJ : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j ↦ A (eI i).1 (eJ j).1
      let A_IJR : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ AR (eI i).1 (eJ j).1
      have hdetQ : A_IJ.det ≠ 0 := fun h0 ↦ hdetR (by
        have h1 : (RingHom.mapMatrix (Rat.castHom ℝ) A_IJ).det = 0 := by
          rw [← RingHom.map_det, h0, map_zero]
        exact h1)
      let vJ : Fin r → ℚ := A_IJ⁻¹ *ᵥ fun i ↦ b (eI i).1
      let vQ : n → ℚ := fun j ↦ if hj : j ∈ J then vJ (eJ.symm ⟨j, hj⟩) else 0
      have hx_in : ∀ u : Fin r, x (eJ u).1 = (vJ u : ℝ) := by
        have h1 : A_IJR *ᵥ (fun u : Fin r ↦ x (eJ u).1) = fun i ↦ bR (eI i).1 := funext fun i ↦ by
          rw [← congrFun hx_eq (eI i).1]
          simp only [A_IJR, AR, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [sum_restrict_pos_filter x _ (fun j hj ↦ by simp [hj]) hx0]
          exact Equiv.sum_comp eJ (fun j : J ↦ A.map Rat.cast (eI i).1 j.1 * x j.1)
        have h2 : A_IJR *ᵥ (fun u : Fin r ↦ (vJ u : ℝ)) = fun i ↦ bR (eI i).1 :=
          rat_cast_mulVec_eq A_IJ (fun i ↦ b (eI i).1) vJ (by
            simp only [vJ, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetQ), Matrix.one_mulVec])
        have hinv := congrArg (A_IJR⁻¹ *ᵥ ·) (show A_IJR *ᵥ ((fun u ↦ x (eJ u).1) -
          fun u ↦ (vJ u : ℝ)) = 0 by rw [Matrix.mulVec_sub, h1, h2, sub_self])
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetR),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv; exact congrFun (sub_eq_zero.mp hinv)
      have hx_cast : x = fun j ↦ (vQ j : ℝ) := funext fun j ↦ by
        dsimp [vQ]; split_ifs with hj
        · simpa using hx_in (eJ.symm ⟨j, hj⟩)
        · simp [eq_zero_of_notMem_pos_filter hx0 hj]
      rw [hx_cast]; exact hU vQ ((mem_stdCandidateVertices_iff A b vQ).mpr
        ⟨r, I, J, hI, rfl, hdetQ, rfl, funext fun i ↦ Rat.cast_inj (α := ℝ).mp (by
          have hi := congrFun hx_eq i; rw [hx_cast] at hi
          simpa [AR, bR, Matrix.mulVec, dotProduct] using hi),
          fun j ↦ Rat.cast_nonneg.mp (by have hj := hx0 j; rw [hx_cast] at hj; exact hj)⟩)
    · rw [Fintype.not_linearIndependent_iff] at hli; obtain ⟨δ₀, hδ₀_sum, hδ₀_ne⟩ := hli
      let δ : n → ℝ := fun j ↦ if hj : j ∈ J then δ₀ ⟨j, hj⟩ else 0
      have hδ_out : ∀ j, x j = 0 → δ j = 0 := fun j hx0_j ↦ by
        simp [δ, show j ∉ J from fun hmem ↦ (mem_filter.mp hmem).2.ne' hx0_j]
      have hδ_mul : AR *ᵥ δ = 0 := funext fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [sum_restrict_pos_filter x _ (fun j hj ↦ by simp [hδ_out j hj]) hx0]
        have hi := congrFun hδ₀_sum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        convert hi using 2 with u; simp [δ, mul_comm]
      have hδ_ne : ∃ j ∈ J, δ j ≠ 0 := by
        obtain ⟨⟨j, hj⟩, hne⟩ := hδ₀_ne; exact ⟨j, hj, by simp [δ, hj, hne]⟩
      have hpos_ex : ∃ j, 0 < δ j := by
        by_contra hall; push Not at hall; obtain ⟨j, _, hne⟩ := hδ_ne
        exact hne (neg_eq_zero.mp (congrFun (hnoray (-δ)
          (by rw [Matrix.mulVec_neg, hδ_mul, neg_zero]) fun i ↦ neg_nonneg.mpr (hall i)) j))
      have hneg_ex : ∃ j, δ j < 0 := by
        by_contra hall; push Not at hall; obtain ⟨j, _, hne⟩ := hδ_ne
        exact hne (congrFun (hnoray δ hδ_mul hall) j)
      obtain ⟨εp, εm, hεp_pos, hεm_pos, hplus0, hminus0, hlt_plus, hlt_minus, hcomb⟩ :=
        exists_conv_comb_smaller_support x δ hx0 hδ_out hpos_ex hneg_ex
      have hden_pos : 0 < εp + εm := by linarith
      have hstep_eq : ∀ s : ℝ, AR *ᵥ (x + s • δ) = bR := fun s ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx_eq, hδ_mul, smul_zero, add_zero]
      have hconv := hf_conv (εm / (εp + εm)) (εp / (εp + εm)) (x + εp • δ) (x + (-εm) • δ)
        (div_nonneg hεm_pos.le hden_pos.le) (div_nonneg hεp_pos.le hden_pos.le)
        (by field_simp [hden_pos.ne']; ring)
      rw [← hcomb] at hconv; have hu1 := ih _ (hstep_eq εp) hplus0 (by omega)
      have hu2 := ih _ (hstep_eq (-εm)) hminus0 (by omega)
      have hsumU : (εm / (εp + εm)) * U + (εp / (εp + εm)) * U = U := by
        field_simp [hden_pos.ne']; ring
      nlinarith [div_nonneg hεm_pos.le hden_pos.le, div_nonneg hεp_pos.le hden_pos.le]

private lemma stdCandidateVertices_ne_nil_of_feasible {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℚ) (b : m → ℚ)
    (hnoray : ∀ w : n → ℝ, A.map (Rat.cast (K := ℝ)) *ᵥ w = 0 → (∀ j, 0 ≤ w j) → w = 0)
    {v₀ : n → ℝ} (hv_eq : A.map (Rat.cast (K := ℝ)) *ᵥ v₀ = fun i ↦ (b i : ℝ))
    (hv0 : ∀ j, 0 ≤ v₀ j) : stdCandidateVertices A b ≠ [] := fun hempty ↦ by
  have h := stdForm_convex_le_max_vertices A b hnoray (fun _ ↦ 0) (fun _ _ _ _ _ _ _ ↦ by simp)
    (-1) (fun v hv ↦ False.elim (by
      change v ∈ stdCandidateVertices A b at hv; rw [hempty] at hv; cases hv)) hv_eq hv0
  linarith

/-- Rational transport LP minimum via standard-form vertex enumeration over `ℚ`. -/
noncomputable def solveRatTransport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (x : (V → Fin k) → ℚ) : ℚ :=
  let verts := stdCandidateVertices ((transportMatrix G k).map Int.cast) (Sum.elim x 0)
  let ub : ℚ := (Fintype.card V : ℚ) * ∑ w : V → Fin k, x w
  (verts.map fun z ↦ ∑ wy : (V → Fin k) × G.Coloring (Fin k),
    (hammingDist wy.1 (wy.2 : V → Fin k) : ℚ) * z wy).foldr min ub

/-- Standard-form constraint matrix for the joint source-target polytope
`{(x, lam) ≥ 0 | ∑ x = 1, ∑ lam = 1, ∑ x_w m(w) - ∑ lam_y m(y) = 0}` over `ℚ`. -/
def sourceStdMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Matrix (Unit ⊕ Unit ⊕ Fin k) ((V → Fin k) ⊕ G.Coloring (Fin k)) ℚ :=
  Matrix.of fun r j ↦ match r, j with
    | .inl (), .inl _ => 1 | .inl (), .inr _ => 0
    | .inr (.inl ()), .inl _ => 0 | .inr (.inl ()), .inr _ => 1
    | .inr (.inr c), .inl w => (profile w c : ℚ)
    | .inr (.inr c), .inr y => -(profile (y : V → Fin k) c : ℚ)

/-- Standard-form right-hand side vector for `sourceStdMatrix`. -/
def sourceStdRhs (k : ℕ) : Unit ⊕ Unit ⊕ Fin k → ℚ := Sum.elim 1 (Sum.elim 1 0)

/-- Effective rational algorithm computing $\Lambda(G) = \max_{\mathbf x \in \mathcal X_G}
\Phi_G(\mathbf x)$ for `k = G.chromaticNumber.toNat`. -/
noncomputable def computeOrdinaryRepSlope {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℚ :=
  let verts := stdCandidateVertices (sourceStdMatrix G k) (sourceStdRhs k)
  (verts.map fun xl ↦ solveRatTransport G k (fun w ↦ xl (.inl w))).foldr max 0

private lemma list_foldr_min_le (ub : ℚ) : ∀ (l : List ℚ) (q : ℚ), q ∈ l → l.foldr min ub ≤ q
  | [], _, hq => by cases hq
  | _ :: t, q, hq => by
    simp only [List.foldr_cons]; rcases List.mem_cons.mp hq with rfl | hm
    · exact min_le_left _ _
    · exact min_le_of_right_le (list_foldr_min_le ub t q hm)

private lemma list_foldr_min_mem (ub : ℚ) :
    ∀ l : List ℚ, l ≠ [] → (∀ q ∈ l, q ≤ ub) → l.foldr min ub ∈ l
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => by simp [min_eq_left (hall a List.mem_cons_self)]
  | a :: b :: t, _, hall => by
    change min a ((b :: t).foldr min ub) ∈ a :: b :: t
    have hm := list_foldr_min_mem ub (b :: t) (List.cons_ne_nil _ _)
      fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    rcases le_total a ((b :: t).foldr min ub) with h | h
    · rw [min_eq_left h]; exact List.mem_cons_self
    · rw [min_eq_right h]; exact List.mem_cons_of_mem _ hm

private lemma list_foldr_max_le : ∀ (l : List ℚ) (q : ℚ), q ∈ l → q ≤ l.foldr max 0
  | [], _, hq => by cases hq
  | _ :: t, q, hq => by
    simp only [List.foldr_cons]; rcases List.mem_cons.mp hq with rfl | hm
    · exact le_max_left _ _
    · exact le_max_of_le_right (list_foldr_max_le t q hm)

private lemma list_foldr_max_mem : ∀ l : List ℚ, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => Or.inl rfl
  | a :: t => by
    simp only [List.foldr_cons]; rcases le_total a (t.foldr max 0) with h | h
    · rw [max_eq_right h]; exact (list_foldr_max_mem t).imp id (List.mem_cons_of_mem _)
    · rw [max_eq_left h]; exact Or.inr List.mem_cons_self

private lemma list_foldr_max_le_of_forall :
    ∀ (l : List ℚ) (B : ℚ), 0 ≤ B → (∀ q ∈ l, q ≤ B) → l.foldr max 0 ≤ B
  | [], _, hB, _ => hB
  | u :: us, B, hB, hl => by
    simp only [List.foldr_cons]; exact max_le (hl u List.mem_cons_self)
      (list_foldr_max_le_of_forall us B hB fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))

private lemma transport_noray {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (w : (V → Fin k) × G.Coloring (Fin k) → ℝ)
    (hw_eq : ((transportMatrix G k).map Int.cast) *ᵥ w = 0) (hw0 : ∀ wy, 0 ≤ w wy) : w = 0 := by
  ext wy; have hrow : ∑ y : G.Coloring (Fin k), w (wy.1, y) = 0 := by
    have h := congrFun hw_eq (.inl wy.1)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transportMatrix_inl,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_one,
      Int.cast_zero, Pi.zero_apply] at h; rw [Finset.sum_comm] at h; simpa using h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hw0 (wy.1, y)).mp hrow wy.2 (mem_univ _)

/-- `solveRatTransport` computes the exact fractional repair cost `fracRepairCost G k x` for every
feasible rational source distribution `x`. -/
theorem solveRatTransport_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) {x : (V → Fin k) → ℚ}
    (hfeas : ∃ z, IsFracTransport G k (fun w ↦ (x w : ℝ)) z) :
    (solveRatTransport G k x : ℝ) = fracRepairCost G k (fun w ↦ (x w : ℝ)) := by
  let A : Matrix ((V → Fin k) ⊕ Fin k) ((V → Fin k) × G.Coloring (Fin k)) ℚ :=
    (transportMatrix G k).map Int.cast
  let b : (V → Fin k) ⊕ Fin k → ℚ := Sum.elim x 0; let verts := stdCandidateVertices A b
  let ub : ℚ := (Fintype.card V : ℚ) * ∑ w : V → Fin k, x w
  let costQ : ((V → Fin k) × G.Coloring (Fin k) → ℚ) → ℚ := fun z ↦
    ∑ wy : (V → Fin k) × G.Coloring (Fin k), (hammingDist wy.1 (wy.2 : V → Fin k) : ℚ) * z wy
  have hA_map : A.map (Rat.cast (K := ℝ)) = (transportMatrix G k).map Int.cast :=
    funext fun _ ↦ funext fun _ ↦ by simp [A]
  have hb_map : (fun i ↦ (b i : ℝ)) = Sum.elim (fun w ↦ (x w : ℝ)) 0 := by ext (w | c) <;> simp [b]
  have hvert_feas : ∀ z ∈ verts,
      IsFracTransport G k (fun w ↦ (x w : ℝ)) (fun wy ↦ (z wy : ℝ)) := fun z hz ↦ by
    obtain ⟨_, _, _, _, _, _, _, hAz, hz0⟩ := (mem_stdCandidateVertices_iff A b z).mp hz
    exact (isFracTransport_iff_isPrimalFeasible G k _ _).mpr
      ⟨hA_map ▸ hb_map ▸ rat_cast_mulVec_eq A b z hAz, fun wy ↦ Rat.cast_nonneg.mpr (hz0 wy)⟩
  obtain ⟨zopt, _, hzopt_tr, _, hzopt_eq, _⟩ := exists_isFracTransport_optimal G k hfeas
  have hzopt_pf := (isFracTransport_iff_isPrimalFeasible G k _ zopt).mp hzopt_tr
  have hnoray : ∀ w : (V → Fin k) × G.Coloring (Fin k) → ℝ,
      A.map (Rat.cast (K := ℝ)) *ᵥ w = 0 → (∀ j, 0 ≤ w j) → w = 0 :=
    fun w hw_eq hw0 ↦ transport_noray G k w (hA_map ▸ hw_eq) hw0
  have hlower : (solveRatTransport G k x : ℝ) ≤ fracRepairCost G k (fun w ↦ (x w : ℝ)) := by
    have h1 := stdForm_convex_le_max_vertices A b hnoray
      (fun z ↦ -(∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * z wy))
      (fun a c u v _ _ _ ↦ by rw [sum_lin_right]; linarith) (U := -(solveRatTransport G k x : ℝ))
      (fun z hz ↦ by
        have hleR : (((verts.map costQ).foldr min ub : ℚ) : ℝ) ≤ ((costQ z : ℚ) : ℝ) :=
          Rat.cast_le.mpr (list_foldr_min_le ub (verts.map costQ) (costQ z)
            (List.mem_map.mpr ⟨z, hz, rfl⟩))
        have hsolve_eq : (solveRatTransport G k x : ℝ) = ((verts.map costQ).foldr min ub : ℚ) :=
          rfl
        rw [hsolve_eq]
        dsimp [costQ] at hleR
        push_cast at hleR
        linarith) (by rw [hA_map, hb_map]; exact hzopt_pf.1) hzopt_pf.2
    linarith [hzopt_eq]
  have hverts_ne : verts ≠ [] := stdCandidateVertices_ne_nil_of_feasible A b hnoray
    (by rw [hA_map, hb_map]; exact hzopt_pf.1) hzopt_pf.2
  have hmem_min := list_foldr_min_mem ub (verts.map costQ)
    (fun h ↦ hverts_ne (List.map_eq_nil_iff.mp h)) (fun q hq ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      have hzf := hvert_feas z hz; refine Rat.cast_le (K := ℝ).mp ?_; dsimp [costQ, ub]; push_cast
      exact (Finset.sum_le_sum fun wy _ ↦ mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hammingDist_le_card_fintype) (hzf.1 wy)).trans_eq (by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ hzf.2.1 w)))
  obtain ⟨z', hz', heq'⟩ := List.mem_map.mp hmem_min
  have hupper : fracRepairCost G k (fun w ↦ (x w : ℝ)) ≤ (solveRatTransport G k x : ℝ) := by
    have hsolve_eq : (solveRatTransport G k x : ℝ) = ((verts.map costQ).foldr min ub : ℚ) := rfl
    rw [hsolve_eq, ← heq']; dsimp [costQ]; push_cast
    exact fracRepairCost_le_of_isFracTransport (hvert_feas z' hz')
  exact le_antisymm hlower hupper

private lemma sourceStd_eq_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (xl : (V → Fin k) ⊕ G.Coloring (Fin k) → ℝ) :
    ((sourceStdMatrix G k).map Rat.cast *ᵥ xl = fun r ↦ (sourceStdRhs k r : ℝ)) ↔
      (∑ w, xl (.inl w) = 1) ∧ (∑ y, xl (.inr y) = 1) ∧
      ∑ y : G.Coloring (Fin k), xl (.inr y) • realProfile (y : V → Fin k) =
        ∑ w : V → Fin k, xl (.inl w) • realProfile w := by
  have hrow3 : ∀ c : Fin k, ((sourceStdMatrix G k).map Rat.cast *ᵥ xl) (.inr (.inr c)) =
      ∑ w : V → Fin k, xl (.inl w) * (profile w c : ℝ) -
        ∑ y : G.Coloring (Fin k), xl (.inr y) * (profile (y : V → Fin k) c : ℝ) := fun c ↦ by
    simp only [sourceStdMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Rat.cast_natCast, Rat.cast_neg, mul_comm, neg_mul,
      Finset.sum_neg_distrib]; ring
  refine ⟨fun h ↦ ⟨?_, ?_, funext fun c ↦ ?_⟩, fun ⟨hxsum, hysum, hprof⟩ ↦ funext fun r ↦ ?_⟩
  · simpa [sourceStdMatrix, sourceStdRhs, Matrix.mulVec, dotProduct] using congrFun h (.inl ())
  · simpa [sourceStdMatrix, sourceStdRhs, Matrix.mulVec, dotProduct] using
      congrFun h (.inr (.inl ()))
  · have hc := (hrow3 c).symm.trans (congrFun h (.inr (.inr c)))
    simp only [sourceStdRhs, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, realProfile] at hc ⊢; linarith
  · rcases r with ⟨⟩ | (⟨⟩ | c)
    · simpa [sourceStdMatrix, sourceStdRhs, Matrix.mulVec, dotProduct] using hxsum
    · simpa [sourceStdMatrix, sourceStdRhs, Matrix.mulVec, dotProduct] using hysum
    · have hc := congrFun hprof c; simp only [sourceStdRhs, Sum.elim_inr, Pi.zero_apply,
        Rat.cast_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realProfile] at hc ⊢
      rw [hrow3]; linarith

private lemma sourceStd_noray {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (w : (V → Fin k) ⊕ G.Coloring (Fin k) → ℝ)
    (hw_eq : (sourceStdMatrix G k).map Rat.cast *ᵥ w = 0) (hw0 : ∀ j, 0 ≤ w j) : w = 0 := by
  have hxsum : ∑ u, w (.inl u) = 0 := by
    simpa [sourceStdMatrix, Matrix.mulVec, dotProduct] using congrFun hw_eq (.inl ())
  have hysum : ∑ y, w (.inr y) = 0 := by
    simpa [sourceStdMatrix, Matrix.mulVec, dotProduct] using congrFun hw_eq (.inr (.inl ()))
  ext (u | y)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ hw0 (.inl u')).mp hxsum u (mem_univ u)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hw0 (.inr y')).mp hysum y (mem_univ y)

/-- `computeOrdinaryRepSlope G k` computes the exact rational value of `ordinaryRepSlope G`
whenever `k = G.chromaticNumber.toNat`. -/
theorem computeOrdinaryRepSlope_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.chromaticNumber.toNat = k) :
    (computeOrdinaryRepSlope G k : ℝ) = ordinaryRepSlope G := by
  subst hk; rw [ordinaryRepSlope_eq_sSup]
  let k := G.chromaticNumber.toNat; have hcol : G.Colorable k := colorable_chromaticNumber_toNat G
  let verts := stdCandidateVertices (sourceStdMatrix G k) (sourceStdRhs k)
  have hvert_in : ∀ xl ∈ verts, (fun w ↦ (xl (.inl w) : ℝ)) ∈ fracSourceSet G k := fun xl hxl ↦ by
    obtain ⟨_, _, _, _, _, _, _, hMx, hxl0⟩ := (mem_stdCandidateVertices_iff _ _ xl).mp hxl
    obtain ⟨hxsum, hysum, hprof⟩ := (sourceStd_eq_iff G k _).mp (rat_cast_mulVec_eq _ _ xl hMx)
    exact rat_pair_mem_fracSourceSet G k (fun w ↦ hxl0 (.inl w)) (by exact_mod_cast hxsum)
      (fun y ↦ hxl0 (.inr y)) (by exact_mod_cast hysum) hprof
  have hvert_val : ∀ xl ∈ verts, (solveRatTransport G k (fun w ↦ xl (.inl w)) : ℝ) =
        fracRepairCost G k (fun w ↦ (xl (.inl w) : ℝ)) := fun xl hxl ↦
    solveRatTransport_spec G k (mem_fracSourceSet_iff_isFracTransport (hvert_in xl hxl))
  refine le_antisymm ?_ (csSup_le ((fracSourceSet_nonempty_of_colorable hcol).image _) ?_)
  · dsimp [computeOrdinaryRepSlope]; rcases list_foldr_max_mem
        (verts.map fun xl ↦ solveRatTransport G k (fun w ↦ xl (.inl w))) with h0 | hmem
    · rw [h0, Rat.cast_zero, ← ordinaryRepSlope_eq_sSup]; exact ordinaryRepSlope_nonneg G
    · obtain ⟨xl, hxl, heq⟩ := List.mem_map.mp hmem; rw [← heq, hvert_val xl hxl]
      exact le_csSup (bddAbove_fracRepairCost_image G k) ⟨_, hvert_in xl hxl, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨lam, hlam0, hlamsum, hprof⟩ := (mem_convexHull_feasibleProfiles_iff G k _).mp hx.2.2
    obtain ⟨_, ustar, _, hustar_dual, _, hustar_eq⟩ :=
      exists_isFracTransport_optimal G k (mem_fracSourceSet_iff_isFracTransport hx)
    rw [← hustar_eq]; refine stdForm_convex_le_max_vertices (sourceStdMatrix G k) (sourceStdRhs k)
      (sourceStd_noray G k) (fun xl ↦ ∑ w, xl (.inl w) * ustar (.inl w)) (fun a c u v _ _ _ ↦ by
        simpa [Pi.add_apply, Pi.smul_apply] using
          (sum_lin_left a c (fun w ↦ u (.inl w)) (fun w ↦ v (.inl w)) (fun w ↦ ustar (.inl w))).le)
      (computeOrdinaryRepSlope G k : ℝ) (fun xl hxl ↦
        ((dual_le_fracRepairCost (mem_fracSourceSet_iff_isFracTransport (hvert_in xl hxl))
          hustar_dual).trans_eq (hvert_val xl hxl).symm).trans
          (Rat.cast_le.mpr (list_foldr_max_le _ _ (List.mem_map.mpr ⟨xl, hxl, rfl⟩))))
      ((sourceStd_eq_iff G k (Sum.elim x lam)).mpr ⟨hx.2.1, hlamsum, hprof⟩)
      (fun j ↦ by cases j <;> simp [hx.1, hlam0])

/-- **Theorem 4.9(a) (rationality)**: $\Lambda(G)$ is rational for every finite graph `G`. -/
theorem ordinaryRepSlope_rational {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ q : ℚ, (q : ℝ) = ordinaryRepSlope G := by
  classical
  exact ⟨computeOrdinaryRepSlope G G.chromaticNumber.toNat, computeOrdinaryRepSlope_spec G rfl⟩

/-- Existence of a rational optimal source-target pair `(x*, lam*)` attaining
`ordinaryRepSlope G`. -/
theorem exists_rational_optimal_fracSource {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    let k := G.chromaticNumber.toNat
    ∃ (x : (V → Fin k) → ℚ) (lam : G.Coloring (Fin k) → ℚ), (∀ w, 0 ≤ x w) ∧ (∑ w, x w = 1) ∧
      (∀ y, 0 ≤ lam y) ∧ (∑ y, lam y = 1) ∧
      (∑ y : G.Coloring (Fin k), (lam y : ℝ) • realProfile (y : V → Fin k) =
        ∑ w : V → Fin k, (x w : ℝ) • realProfile w) ∧
      fracRepairCost G k (fun w ↦ (x w : ℝ)) = ordinaryRepSlope G := by
  classical
  intro k; let verts := stdCandidateVertices (sourceStdMatrix G k) (sourceStdRhs k)
  have hverts_ne : verts ≠ [] := by
    obtain ⟨x₀, hx₀⟩ := fracSourceSet_nonempty_of_colorable (colorable_chromaticNumber_toNat G)
    obtain ⟨lam₀, hlam0, hlamsum, hprof⟩ := (mem_convexHull_feasibleProfiles_iff G k _).mp hx₀.2.2
    exact stdCandidateVertices_ne_nil_of_feasible _ _ (sourceStd_noray G k)
      ((sourceStd_eq_iff G k (Sum.elim x₀ lam₀)).mpr ⟨hx₀.2.1, hlamsum, hprof⟩)
      (fun j ↦ by cases j <;> simp [hx₀.1, hlam0])
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil verts hverts_ne
  obtain ⟨xl_max, hxl_max_mem, hxl_ge⟩ := Finset.exists_max_image verts.toFinset
    (fun xl ↦ solveRatTransport G k (fun w ↦ xl (.inl w))) ⟨x₀, List.mem_toFinset.mpr hx₀⟩
  have hxl_max : xl_max ∈ verts := List.mem_toFinset.mp hxl_max_mem
  obtain ⟨_, _, _, _, _, _, _, hMx, hxl0⟩ := (mem_stdCandidateVertices_iff _ _ xl_max).mp hxl_max
  obtain ⟨hxsumR, hysumR, hprofR⟩ := (sourceStd_eq_iff G k _).mp (rat_cast_mulVec_eq _ _ xl_max hMx)
  have hx_max_in := rat_pair_mem_fracSourceSet G k (fun w ↦ hxl0 (.inl w))
    (by exact_mod_cast hxsumR) (fun y ↦ hxl0 (.inr y)) (by exact_mod_cast hysumR) hprofR
  have hval := solveRatTransport_spec G k (mem_fracSourceSet_iff_isFracTransport hx_max_in)
  have hx_max_eq : fracRepairCost G k (fun w ↦ (xl_max (.inl w) : ℝ)) = ordinaryRepSlope G := by
    rw [← computeOrdinaryRepSlope_spec G (rfl : G.chromaticNumber.toNat = k), ← hval]; congr 1
    refine le_antisymm (list_foldr_max_le _ _ (List.mem_map.mpr ⟨xl_max, hxl_max, rfl⟩))
      (list_foldr_max_le_of_forall _ _ (Rat.cast_nonneg.mp (hval ▸ fracRepairCost_nonneg G k _))
        fun q hq ↦ ?_)
    obtain ⟨xl', hxl', rfl⟩ := List.mem_map.mp hq; exact hxl_ge xl' (List.mem_toFinset.mpr hxl')
  refine ⟨fun w ↦ xl_max (.inl w), fun y ↦ xl_max (.inr y), fun w ↦ hxl0 (.inl w),
    by exact_mod_cast hxsumR, fun y ↦ hxl0 (.inr y), by exact_mod_cast hysumR, hprofR, hx_max_eq⟩

/-- Support-size reduction in **Theorem 4.9(a)**: on any nonempty finite graph (`1 ≤ k`), any
distribution `x ∈ fracSourceSet G k` can be replaced by `x' ∈ fracSourceSet G k` supported on at
most `k` source words without decreasing `fracRepairCost G k`. -/
theorem exists_support_le_k_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} {x : (V → Fin k) → ℝ} (hx : x ∈ fracSourceSet G k) :
    ∃ x' ∈ fracSourceSet G k, #(univ.filter fun w : V → Fin k ↦ 0 < x' w) ≤ k ∧
      fracRepairCost G k x ≤ fracRepairCost G k x' := by
  suffices h : ∀ (n : ℕ) (x : (V → Fin k) → ℝ), x ∈ fracSourceSet G k →
      #(univ.filter fun w : V → Fin k ↦ 0 < x w) ≤ n →
      ∃ x' ∈ fracSourceSet G k, #(univ.filter fun w : V → Fin k ↦ 0 < x' w) ≤ k ∧
        fracRepairCost G k x ≤ fracRepairCost G k x' from
    h (Fintype.card (V → Fin k)) x hx (Finset.card_le_univ _)
  intro n; induction n with
  | zero => intro x hx hn; exact ⟨x, hx, le_trans hn (Nat.zero_le k), le_rfl⟩
  | succ n ih =>
    intro x hx hn; let S : Finset (V → Fin k) := univ.filter fun w ↦ 0 < x w
    by_cases hle_k : #S ≤ k
    · exact ⟨x, hx, hle_k, le_rfl⟩
    · push Not at hle_k; let L : (S → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
        { toFun := fun δ ↦ ∑ w : S, δ w • realProfile w.1
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
        have hrank := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrank
        have hle1 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin k → ℝ) :=
          Submodule.finrank_le _
        rw [Module.finrank_pi, Fintype.card_coe] at hrank
        rw [Module.finrank_pi, Fintype.card_fin] at hle1
        omega
      obtain ⟨δ₀, hδ₀_ker, hδ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show LinearMap.ker L ≠ ⊥ from fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot))
      have hker_eq : L δ₀ = 0 := LinearMap.mem_ker.mp hδ₀_ker
      have hδ₀_sum : ∑ w : S, δ₀ w = 0 := by
        have hsum_c : ∑ c : Fin k, (∑ w : S, δ₀ w • realProfile w.1) c = 0 := by
          change ∑ c : Fin k, L δ₀ c = 0
          rw [hker_eq]; simp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realProfile] at hsum_c
        rw [Finset.sum_comm] at hsum_c
        have hcard_w : ∀ w : S, (∑ c : Fin k, δ₀ w * (profile w.1 c : ℝ)) =
            δ₀ w * (Fintype.card V : ℝ) := fun w ↦ by
          rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_profile_eq_card w.1
        simp only [hcard_w, ← Finset.sum_mul] at hsum_c
        exact (mul_eq_zero.mp hsum_c).resolve_right (Nat.cast_pos.mpr Fintype.card_pos).ne'
      let δ : (V → Fin k) → ℝ := fun w ↦ if hw : w ∈ S then δ₀ ⟨w, hw⟩ else 0
      have hδ_ne : ∃ w ∈ S, δ w ≠ 0 := by
        obtain ⟨w, hne⟩ := Function.ne_iff.mp hδ₀_ne
        exact ⟨w.1, w.2, by simpa [δ, w.2] using hne⟩
      have hδ_out : ∀ w, x w = 0 → δ w = 0 := fun w hx0_w ↦ by
        simp [δ, show w ∉ S from fun hmem ↦ (mem_filter.mp hmem).2.ne' hx0_w]
      have hδ_sum : ∑ w : V → Fin k, δ w = 0 := by
        rw [sum_restrict_pos_filter x _ hδ_out hx.1]; convert hδ₀_sum using 2 with u; simp [δ]
      have hδ_prof : ∑ w : V → Fin k, δ w • realProfile w = 0 := by
        rw [sum_restrict_pos_filter x _ (fun w hw ↦ by simp [hδ_out w hw]) hx.1]
        have hsub : ∑ u : S, δ u.1 • realProfile u.1 = ∑ u : S, δ₀ u • realProfile u.1 :=
          Finset.sum_congr rfl fun u _ ↦ by simp [δ, u.2]
        exact hsub.trans hker_eq
      have hpos_ex : ∃ w, 0 < δ w := by
        by_contra hall; push Not at hall; obtain ⟨w, _, hne⟩ := hδ_ne
        exact hne (neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          neg_nonneg.mpr (hall u)).mp (by simp [Finset.sum_neg_distrib, hδ_sum]) w (mem_univ w)))
      have hneg_ex : ∃ w, δ w < 0 := by
        by_contra hall; push Not at hall; obtain ⟨w, _, hne⟩ := hδ_ne
        exact hne ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hall u).mp hδ_sum w (mem_univ w))
      obtain ⟨εp, εm, hεp_pos, hεm_pos, hplus0, hminus0, hlt_plus, hlt_minus, hcomb⟩ :=
        exists_conv_comb_smaller_support x δ hx.1 hδ_out hpos_ex hneg_ex
      have hstep_in : ∀ (s : ℝ), (∀ w, 0 ≤ (x + s • δ) w) → x + s • δ ∈ fracSourceSet G k :=
        fun s hs ↦ ⟨hs, by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hx.2.1, hδ_sum, mul_zero, add_zero], by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
            Finset.sum_add_distrib, ← Finset.smul_sum, hδ_prof, smul_zero, add_zero]
          exact hx.2.2⟩
      have hplus_in := hstep_in εp hplus0; have hminus_in := hstep_in (-εm) hminus0
      have hden_pos : 0 < εp + εm := by linarith
      let θ : Fin 2 → ℝ := ![εm / (εp + εm), εp / (εp + εm)]
      let xs : Fin 2 → (V → Fin k) → ℝ := ![x + εp • δ, x + (-εm) • δ]
      have hconv_mid := fracRepairCost_convex_comb G k θ xs
        (fun i ↦ by fin_cases i <;> exact div_nonneg (by linarith) hden_pos.le)
        (fun i : Fin 2 ↦ match i with
          | ⟨0, _⟩ => mem_fracSourceSet_iff_isFracTransport hplus_in
          | ⟨1, _⟩ => mem_fracSourceSet_iff_isFracTransport hminus_in)
      have hcomb' : ∑ i : Fin 2, θ i • xs i = x := by
        simpa [θ, xs, Fin.sum_univ_two] using hcomb.symm
      rw [hcomb'] at hconv_mid
      simp only [θ, xs, Fin.sum_univ_two] at hconv_mid
      rcases le_or_le_of_convex_le (div_nonneg hεm_pos.le hden_pos.le)
          (div_nonneg hεp_pos.le hden_pos.le) (by field_simp [hden_pos.ne']; ring) hconv_mid with
        hcost | hcost
      · obtain ⟨x', hx', hk', hcost'⟩ := ih _ hplus_in (by omega)
        exact ⟨x', hx', hk', hcost.trans hcost'⟩
      · obtain ⟨x', hx', hk', hcost'⟩ := ih _ hminus_in (by omega)
        exact ⟨x', hx', hk', hcost.trans hcost'⟩

/-- **Theorem 4.9(a) (attainment with support size `≤ k`)**: on any nonempty finite graph `G` with
`k = G.chromaticNumber.toNat`, `ordinaryRepSlope G` is attained by a source distribution
`x* ∈ fracSourceSet G k` having at most `k` positive coordinates. -/
theorem exists_optimal_fracSource_card_support_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    let k := G.chromaticNumber.toNat
    ∃ x ∈ fracSourceSet G k, #(univ.filter fun w : V → Fin k ↦ 0 < x w) ≤ k ∧
      fracRepairCost G k x = ordinaryRepSlope G := by
  intro k; obtain ⟨xQ, lamQ, hx0, hxsum, hlam0, hlamsum, hprof, hcost⟩ :=
    exists_rational_optimal_fracSource G
  obtain ⟨x', hx', hk', hge⟩ := exists_support_le_k_ge G
    (rat_pair_mem_fracSourceSet G k hx0 hxsum hlam0 hlamsum hprof)
  rw [ordinaryRepSlope_eq_sSup] at hcost ⊢; exact ⟨x', hx', hk', le_antisymm
    (le_csSup (bddAbove_fracRepairCost_image G k) ⟨x', hx', rfl⟩) (hcost ▸ hge)⟩

end Theorem49a

/-! ### Integer repair cost and Graver IP proximity bound (`\eqref{union:fixed-rounding}`) -/

section GraverProximity

/-- Feasibility of an integer transport plan $z_{wy} \in \mathbb N$ realizing integer source
word counts `x : (V → Fin k) → ℕ`. -/
def IsIntTransport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : (V → Fin k) → ℕ) (z : (V → Fin k) × G.Coloring (Fin k) → ℕ) : Prop :=
  (∀ w : V → Fin k, ∑ y : G.Coloring (Fin k), z (w, y) = x w) ∧
  (∀ c : Fin k, ∑ wy : (V → Fin k) × G.Coloring (Fin k),
    (z wy : ℤ) * ((profile (wy.2 : V → Fin k) c : ℤ) - (profile wy.1 c : ℤ)) = 0)

/-- Existence of an integer transport plan realizing `x`. -/
def intRepairFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : (V → Fin k) → ℕ) : Prop := ∃ z, IsIntTransport G k x z

/-- Set of achieved integer repair costs for `x`. -/
def intRepairSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : (V → Fin k) → ℕ) : Set ℕ :=
  {v : ℕ | ∃ z, IsIntTransport G k x z ∧ v = ∑ wy, hammingDist wy.1 (wy.2 : V → Fin k) * z wy}

/-- Minimum integer repair cost $C_G(\mathbf x)$ over all valid integer transport plans `z`. -/
noncomputable def intRepairCost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (x : (V → Fin k) → ℕ) : ℕ :=
  sInf (intRepairSet G k x)

/-- Explicit Cook–Gerards–Schrijver–Tardos proximity bound derived from the finite Graver basis of
`transportMatrix G k`. -/
noncomputable def graverProximityBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ∑ g ∈ (Matrix.graverBasis_finite (transportMatrix G k)).toFinset, (transportCost G k ⬝ᵥ g).natAbs

lemma isIntTransport_iff_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℕ) (z : (V → Fin k) × G.Coloring (Fin k) → ℕ) :
    IsIntTransport G k x z ↔
      (transportMatrix G k) *ᵥ (fun wy ↦ (z wy : ℤ)) = Sum.elim (fun w ↦ (x w : ℤ)) 0 := by
  refine ⟨fun ⟨hrow, hcol⟩ ↦ funext fun r ↦ ?_, fun hAz ↦ ⟨fun w ↦ ?_, fun c ↦ ?_⟩⟩
  · rcases r with w | c
    · simp only [Matrix.mulVec, dotProduct, transportMatrix_inl, Sum.elim_inl,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]; simpa using congrArg (Nat.cast (R := ℤ)) (hrow w)
    · simpa [Matrix.mulVec, dotProduct, mul_comm] using hcol c
  · have h := congrFun hAz (.inl w)
    simp only [Matrix.mulVec, dotProduct, transportMatrix_inl, Sum.elim_inl,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_comm] at h; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact Int.ofNat_inj.mp (by simpa using h)
  · simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAz (.inr c)

lemma isIntTransport_toFrac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x : (V → Fin k) → ℕ}
    {z : (V → Fin k) × G.Coloring (Fin k) → ℕ} (hz : IsIntTransport G k x z) :
    IsFracTransport G k (fun w ↦ (x w : ℝ)) (fun wy ↦ (z wy : ℝ)) :=
  ⟨fun _ ↦ Nat.cast_nonneg _, fun w ↦ by simpa using congrArg (Nat.cast (R := ℝ)) (hz.1 w),
    fun c ↦ by simpa using congrArg (Int.cast (R := ℝ)) (hz.2 c)⟩

private lemma rat_num_mul_div_den_eq (q : ℚ) {d : ℕ} (hdvd : q.den ∣ d) :
    ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← Rat.mul_den_eq_num,
    mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]

private lemma conformalLe_neg {a b : ℤ} (h : 0 ≤ a * b ∧ |a| ≤ |b|) (ha : a < 0) : b < 0 := by
  have hb0 : b ≠ 0 := fun h0 ↦ by have := h.2; rw [h0, abs_zero, abs_of_neg ha] at this; linarith
  by_contra hge; push Not at hge
  have hb_pos : 0 < b := lt_of_le_of_ne hge (Ne.symm hb0)
  have hneg := mul_neg_of_neg_of_pos ha hb_pos
  linarith [h.1]

private lemma conformalLe_pos {a b : ℤ} (h : 0 ≤ a * b ∧ |a| ≤ |b|) (ha : 0 < a) : 0 < b := by
  have hb0 : b ≠ 0 := fun h0 ↦ by have := h.2; rw [h0, abs_zero, abs_of_pos ha] at this; linarith
  by_contra hle; push Not at hle
  have hb_neg : b < 0 := lt_of_le_of_ne hle hb0
  have hneg := mul_neg_of_pos_of_neg ha hb_neg
  linarith [h.1]

/-- **Cook–Gerards–Schrijver–Tardos proximity bound (`\eqref{union:fixed-rounding}`)**: for every
integer-feasible source count vector `x`, $0 \le C_G(\mathbf x) - \Phi_G(\mathbf x) \le D$. -/
theorem intRepairCost_sub_fracRepairCost_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {x : (V → Fin k) → ℕ} (hfeas : intRepairFeasible G k x) :
    0 ≤ (intRepairCost G k x : ℝ) - fracRepairCost G k (fun w ↦ (x w : ℝ)) ∧
    (intRepairCost G k x : ℝ) - fracRepairCost G k (fun w ↦ (x w : ℝ)) ≤
      (graverProximityBound G k : ℝ) := by
  let A := transportMatrix G k; let c := transportCost G k
  obtain ⟨zInt, hzInt_tr, hzInt_eq⟩ :=
    Nat.sInf_mem (s := intRepairSet G k x) (let ⟨z, hz⟩ := hfeas; ⟨_, z, hz, rfl⟩)
  have hlow : 0 ≤ (intRepairCost G k x : ℝ) - fracRepairCost G k (fun w ↦ (x w : ℝ)) := by
    have h1 := fracRepairCost_le_of_isFracTransport (isIntTransport_toFrac hzInt_tr)
    rw [intRepairCost, hzInt_eq]; push_cast at h1 ⊢; linarith
  let AQ : Matrix ((V → Fin k) ⊕ Fin k) ((V → Fin k) × G.Coloring (Fin k)) ℚ := A.map Int.cast
  let bQ : (V → Fin k) ⊕ Fin k → ℚ := Sum.elim (fun w ↦ (x w : ℚ)) 0
  let cQ : (V → Fin k) × G.Coloring (Fin k) → ℚ := fun wy ↦ (c wy : ℚ)
  obtain ⟨zQ, uQ, hzQ_opt, huQ_opt, heqQ⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      (A := AQ) (b := bQ) (c := cQ) ⟨fun wy ↦ (zInt wy : ℚ), funext fun r ↦ by
        have h1q := congrArg (Int.cast (R := ℚ))
          (congrFun ((isIntTransport_iff_mulVec_eq G k x zInt).mp hzInt_tr) r)
        rcases r with w | col <;> simpa [A, AQ, bQ, Matrix.mulVec, dotProduct] using h1q,
        fun _ ↦ Nat.cast_nonneg _⟩ ⟨0, fun wy ↦ by simp [cQ, c, transportCost]⟩
  obtain ⟨hzQ_pf, hzQ_le⟩ := LinearProgramming.isPrimalOptimal_iff.mp hzQ_opt
  have huQ_df := (LinearProgramming.isDualOptimal_iff.mp huQ_opt).1
  have hzQ_frac : IsFracTransport G k (fun w ↦ (x w : ℝ)) (fun wy ↦ (zQ wy : ℝ)) :=
    (isFracTransport_iff_isPrimalFeasible G k _ _).mpr ⟨funext fun r ↦ by
      have h1 := congrArg (Rat.cast (K := ℝ)) (congrFun hzQ_pf.1 r); rcases r with w | col <;>
        simpa [A, AQ, bQ, Matrix.mulVec, dotProduct, mul_comm, apply_ite] using h1,
      fun wy ↦ Rat.cast_nonneg.mpr (hzQ_pf.2 wy)⟩
  have hPhi_eq_zQ : fracRepairCost G k (fun w ↦ (x w : ℝ)) =
      ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℝ) * (zQ wy : ℝ) := by
    refine le_antisymm (fracRepairCost_le_of_isFracTransport hzQ_frac) ?_
    have h1 := dual_le_fracRepairCost ⟨_, hzQ_frac⟩ (u := fun r ↦ (uQ r : ℝ)) fun wy ↦ by
      have hd : ((AQᵀ *ᵥ uQ) wy : ℝ) ≤ (cQ wy : ℝ) := by exact_mod_cast huQ_df wy
      simpa [A, AQ, cQ, c, transportCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        transportMatrix_inl, transportMatrix_inr, Sum.elim_inl, Sum.elim_inr, Matrix.map_apply,
        ite_mul, one_mul, zero_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte, mul_comm] using hd
    have heqR : ((bQ ⬝ᵥ uQ : ℚ) : ℝ) = ((cQ ⬝ᵥ zQ : ℚ) : ℝ) := by exact_mod_cast heqQ.symm
    simp only [bQ, cQ, c, transportCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_natCast,
      Rat.cast_sum, Rat.cast_mul] at heqR
    push_cast at heqR
    linarith
  let M : ℕ := ∏ wy : (V → Fin k) × G.Coloring (Fin k), (zQ wy).den
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun wy _ ↦ (zQ wy).pos
  let zQInt : (V → Fin k) × G.Coloring (Fin k) → ℤ :=
    fun wy ↦ (zQ wy).num * ((M / (zQ wy).den : ℕ) : ℤ)
  have hzQInt_cast : ∀ wy, (zQInt wy : ℚ) = (M : ℚ) * zQ wy :=
    fun wy ↦ rat_num_mul_div_den_eq (zQ wy) (Finset.dvd_prod_of_mem _ (mem_univ wy))
  let Δ : (V → Fin k) × G.Coloring (Fin k) → ℤ := fun wy ↦ (M : ℤ) * (zInt wy : ℤ) - zQInt wy
  have hΔ_ker : Δ ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr (funext fun r ↦ by
    have h1 := congrArg (Int.cast (R := ℚ))
      (congrFun ((isIntTransport_iff_mulVec_eq G k x zInt).mp hzInt_tr) r)
    have h1q : ((A *ᵥ fun wy ↦ (zInt wy : ℤ)) r : ℚ) = bQ r := by
      rcases r with w | col <;> simpa [A, bQ] using h1
    refine Int.cast_eq_zero.mp (show ((A *ᵥ Δ) r : ℚ) = 0 from ?_); rw [show ((A *ᵥ Δ) r : ℚ) =
      (M : ℚ) * ((A *ᵥ fun wy ↦ (zInt wy : ℤ)) r : ℚ) - (M : ℚ) * ((AQ *ᵥ zQ) r : ℚ) by
      simp only [Δ, A, AQ, Matrix.mulVec, dotProduct, Matrix.map_apply]; push_cast
      simp only [hzQInt_cast, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring, h1q, congrFun hzQ_pf.1 r, sub_self])
  obtain ⟨r, g, α, _, hg_grav, hg_conf, hg_inj, hΔ_eq⟩ :=
    Matrix.exists_conformal_graver_sum A hΔ_ker
  have hterm_bound : ∀ i : Fin r, (α i : ℤ) * (c ⬝ᵥ g i) ≤ (M : ℤ) * (c ⬝ᵥ g i).natAbs := by
    intro i; have hgi_ker : A *ᵥ g i = 0 := (hg_grav i).1; have hcg_nonneg : 0 ≤ c ⬝ᵥ g i := by
      let zQ' := fun wy ↦ zQ wy + (1 / (M : ℚ)) * (g i wy : ℚ)
      have hzQ'_feas : LinearProgramming.IsPrimalFeasible AQ bQ zQ' := ⟨funext fun row ↦ by
        have hAgi : (AQ *ᵥ fun wy ↦ (g i wy : ℚ)) row = 0 := by
          simpa [AQ, Matrix.mulVec, dotProduct] using
            congrArg (Int.cast (R := ℚ)) (congrFun hgi_ker row)
        rw [show (AQ *ᵥ zQ') row = (AQ *ᵥ zQ) row + (1 / (M : ℚ)) *
            (AQ *ᵥ fun wy ↦ (g i wy : ℚ)) row by
          simp only [zQ', Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          congrFun hzQ_pf.1 row, hAgi, mul_zero, add_zero], fun wy ↦ by
        dsimp [zQ']; by_cases hneg : g i wy < 0
        · have habs := (hg_conf i wy).2
          rw [abs_of_neg hneg, abs_of_neg (conformalLe_neg (hg_conf i wy) hneg)] at habs
          have h1 : ((-g i wy : ℤ) : ℚ) ≤ ((-Δ wy : ℤ) : ℚ) := Int.cast_le.mpr habs
          have hΔ_q : ((-Δ wy : ℤ) : ℚ) = (M : ℚ) * zQ wy - (M : ℚ) * (zInt wy : ℚ) := by
            simp [Δ, hzQInt_cast]
          push_cast at h1 hΔ_q
          have hmul_le : -(g i wy : ℚ) ≤ (zQ wy - (zInt wy : ℚ)) * (M : ℚ) := by linarith
          have hdiv : -(g i wy : ℚ) / (M : ℚ) ≤ zQ wy - (zInt wy : ℚ) :=
            (div_le_iff₀ (Nat.cast_pos (α := ℚ).mpr hM_pos)).mpr hmul_le
          linarith [show (1 / (M : ℚ)) * (g i wy : ℚ) = -(-(g i wy : ℚ) / (M : ℚ)) by ring]
        · push Not at hneg; exact add_nonneg (hzQ_pf.2 wy)
            (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M)) (Int.cast_nonneg hneg))⟩
      have hdiff : cQ ⬝ᵥ zQ' - cQ ⬝ᵥ zQ = (1 / (M : ℚ)) * ((c ⬝ᵥ g i : ℤ) : ℚ) := by
        simp only [zQ', cQ, dotProduct, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]; rw [add_sub_cancel_left]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h0 : (0 : ℚ) ≤ cQ ⬝ᵥ zQ' - cQ ⬝ᵥ zQ := sub_nonneg.mpr (hzQ_le zQ' hzQ'_feas)
      rw [hdiff] at h0; exact Int.cast_nonneg_iff.mp (nonneg_of_mul_nonneg_right h0
        (one_div_pos.mpr (Nat.cast_pos.mpr hM_pos)))
    by_cases hcg0 : c ⬝ᵥ g i = 0
    · simp [hcg0]
    · have hα_lt : α i < M := by
        by_contra hge; push Not at hge
        let zInt' := fun wy ↦ (zInt wy - g i wy).toNat
        have hzInt'_cast : ∀ wy, (zInt' wy : ℤ) = (zInt wy : ℤ) - g i wy := fun wy ↦ by
          dsimp [zInt']; rw [Int.toNat_of_nonneg]; refine sub_nonneg.mpr ?_
          by_cases hpos : 0 < g i wy
          · have hΔ_pos := conformalLe_pos (hg_conf i wy) hpos
            have hΔ_wy := congrFun hΔ_eq wy
            simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply] at hΔ_wy
            have hsum_ge : (α i : ℤ) * g i wy ≤ Δ wy := hΔ_wy ▸ Finset.single_le_sum
              (f := fun j : Fin r ↦ (α j : ℤ) * g j wy) (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
                (nonneg_of_mul_nonneg_left (hg_conf j wy).1 hΔ_pos)) (mem_univ i)
            have hzQInt_nn : 0 ≤ zQInt wy :=
              mul_nonneg (Rat.num_nonneg.mpr (hzQ_pf.2 wy)) (Nat.cast_nonneg _)
            have h1 := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hge) hpos.le
            dsimp [Δ] at hsum_ge
            exact Int.le_of_mul_le_mul_left (by linarith) (Int.natCast_pos.mpr hM_pos)
          · push Not at hpos; linarith [Nat.cast_nonneg (α := ℤ) (zInt wy)]
        have hzInt'_tr : IsIntTransport G k x zInt' := (isIntTransport_iff_mulVec_eq G k x _).mpr
          (funext fun row ↦ by
            have h1 := congrFun ((isIntTransport_iff_mulVec_eq G k x zInt).mp hzInt_tr) row
            have h2 : (A *ᵥ g i) row = 0 := congrFun hgi_ker row
            simp only [Matrix.mulVec, dotProduct, hzInt'_cast, mul_sub, Finset.sum_sub_distrib] at *
            linarith)
        have hmin_z : (∑ wy, c wy * (zInt wy : ℤ)) ≤ ∑ wy, c wy * (zInt' wy : ℤ) := by
          dsimp [c, transportCost]
          exact_mod_cast hzInt_eq ▸ Nat.sInf_le (s := intRepairSet G k x) ⟨zInt', hzInt'_tr, rfl⟩
        simp only [hzInt'_cast, c, mul_sub, Finset.sum_sub_distrib] at hmin_z
        have hcg_pos : 0 < ∑ wy, transportCost G k wy * g i wy :=
          lt_of_le_of_ne hcg_nonneg (Ne.symm hcg0)
        linarith
      rw [Int.ofNat_natAbs_of_nonneg hcg_nonneg]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hα_lt.le) hcg_nonneg
  have hsum_bound : c ⬝ᵥ Δ ≤ (M : ℤ) * (graverProximityBound G k : ℤ) := by
    rw [show c ⬝ᵥ Δ = ∑ i : Fin r, (α i : ℤ) * (c ⬝ᵥ g i) by
      rw [hΔ_eq]; simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hnat_le : ∑ i : Fin r, (c ⬝ᵥ g i).natAbs ≤ graverProximityBound G k := by
      dsimp [graverProximityBound]; rw [← Finset.sum_image (f := fun x ↦ (c ⬝ᵥ x).natAbs)
        (s := univ) (g := g) (fun _ _ _ _ hij ↦ hg_inj hij)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Matrix.graverBasis_finite (transportMatrix G k)).mem_toFinset.mpr (hg_grav i)
    exact (Finset.sum_le_sum fun i _ ↦ hterm_bound i).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnat_le) (Nat.cast_nonneg M)))
  have hsumR : (M : ℝ) * ((intRepairCost G k x : ℝ) - fracRepairCost G k (fun w ↦ (x w : ℝ))) ≤
      (M : ℝ) * (graverProximityBound G k : ℝ) := by
    rw [← show ((c ⬝ᵥ Δ : ℤ) : ℝ) =
      (M : ℝ) * ((intRepairCost G k x : ℝ) - fracRepairCost G k (fun w ↦ (x w : ℝ))) by
      rw [intRepairCost, hzInt_eq, hPhi_eq_zQ]; have hzQInt_R : ∀ wy,
        ((zQInt wy : ℤ) : ℝ) = (M : ℝ) * (zQ wy : ℝ) := fun wy ↦ by exact_mod_cast hzQInt_cast wy
      simp only [Δ, c, transportCost, dotProduct, Int.cast_sum, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, hzQInt_R, Nat.cast_sum, Nat.cast_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact_mod_cast hsum_bound
  exact ⟨hlow, le_of_mul_le_mul_left hsumR (Nat.cast_pos.mpr hM_pos)⟩

end GraverProximity

end Papers.arxiv_2610_13556
