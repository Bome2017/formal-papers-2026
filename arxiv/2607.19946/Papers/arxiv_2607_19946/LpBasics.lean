module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.MainTheorem

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# `ℓ_p` Sphere-Intersection Sets and `X₀` Unit-Distance Freeness

Basic definitions and algebraic-independence unit-distance freeness of `X₀` in rational `ℓ_p`
norms (`1 ≤ p : ℚ`) supporting Claim 6 (`main.tex:480-493`) of Didin and Voronov (2026),
*"The chromatic number of Euclidean space with dense color classes"* (`arXiv:2607.19946`):

1. **`ℓ_p` sphere-intersection sets**: `sphereFamilyInterLp` and `sphereTupleInterLp` on
   `PiLp p (fun _ : Fin n ↦ ℝ)`, together with `sphereFamilyInterLp_subset_sphereTupleInterLp`.
2. **Coordinate `ℓ_q` norm/distance bridges**: `piLp_dist_eq_one_iff_rpow`,
   `piLp_norm_eq_sum_rpow`, and `abs_rpow_pow_denom`.
3. **Unit-distance freeness of `X₀` in rational `ℓ_q` (`1 ≤ q : ℚ`)**:
   `unitDistFreeLp_of_indexedCoordsAlgIndep`.

## Main declarations

- `Papers.arxiv_2607_19946.sphereFamilyInterLp`,
  `Papers.arxiv_2607_19946.sphereTupleInterLp`,
  `Papers.arxiv_2607_19946.sphereFamilyInterLp_subset_sphereTupleInterLp`
- `Papers.arxiv_2607_19946.unitDistFreeLp_of_indexedCoordsAlgIndep`

## Source correspondence

- `main.tex:480-493` (Claim 6): sphere-intersection setup and `X₀` unit-distance freeness in
  rational `ℓ_p`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped ENNReal

/-! ### 1. `ℓ_p` Sphere-Intersection Sets and `X₀` Unit-Distance Freeness -/

section LpDefinitions

/-- The `ℓ_p` sphere-intersection set `A^*` of points lying simultaneously on `n` unit `ℓ_p`
spheres, one centered in each set `X j`. -/
def sphereFamilyInterLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (X : Fin n → Set (PiLp p (fun _ : Fin n ↦ ℝ))) :
    Set (PiLp p (fun _ : Fin n ↦ ℝ)) :=
  {y | ∀ j : Fin n, ∃ x ∈ X j, y ∈ unitSphereAt x}

/-- Definitional expansion of `sphereFamilyInterLp`. -/
theorem sphereFamilyInterLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (X : Fin n → Set (PiLp p (fun _ : Fin n ↦ ℝ))) :
    sphereFamilyInterLp p X = {y | ∀ j : Fin n, ∃ x ∈ X j, y ∈ unitSphereAt x} := rfl

/-- Membership characterization for `sphereFamilyInterLp`. -/
@[simp, grind =]
theorem mem_sphereFamilyInterLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {X : Fin n → Set (PiLp p (fun _ : Fin n ↦ ℝ))} {y : PiLp p (fun _ : Fin n ↦ ℝ)} :
    y ∈ sphereFamilyInterLp p X ↔ ∀ j : Fin n, ∃ x ∈ X j, Dist.dist x y = 1 := Iff.rfl

/-- The set of points lying on `n` unit `ℓ_p` spheres with pairwise distinct centers in `X₀`. -/
def sphereTupleInterLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (X₀ : Set (PiLp p (fun _ : Fin n ↦ ℝ))) :
    Set (PiLp p (fun _ : Fin n ↦ ℝ)) :=
  {y | ∃ x : Fin n → PiLp p (fun _ : Fin n ↦ ℝ),
    Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧ ∀ j : Fin n, y ∈ unitSphereAt (x j)}

/-- Definitional expansion of `sphereTupleInterLp`. -/
theorem sphereTupleInterLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (X₀ : Set (PiLp p (fun _ : Fin n ↦ ℝ))) :
    sphereTupleInterLp p X₀ =
      {y | ∃ x : Fin n → PiLp p (fun _ : Fin n ↦ ℝ),
        Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧ ∀ j : Fin n, y ∈ unitSphereAt (x j)} :=
  rfl

/-- Membership characterization for `sphereTupleInterLp`. -/
@[simp, grind =]
theorem mem_sphereTupleInterLp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {X₀ : Set (PiLp p (fun _ : Fin n ↦ ℝ))} {y : PiLp p (fun _ : Fin n ↦ ℝ)} :
    y ∈ sphereTupleInterLp p X₀ ↔
      ∃ x : Fin n → PiLp p (fun _ : Fin n ↦ ℝ),
        Function.Injective x ∧ (∀ j : Fin n, x j ∈ X₀) ∧
          ∀ j : Fin n, Dist.dist (x j) y = 1 :=
  Iff.rfl

/-- When `X : Fin n → Set (PiLp p ...)` consists of pairwise disjoint subsets of `X₀`,
`sphereFamilyInterLp p X ⊆ sphereTupleInterLp p X₀`. -/
theorem sphereFamilyInterLp_subset_sphereTupleInterLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {X₀ : Set (PiLp p (fun _ : Fin n ↦ ℝ))}
    {X : Fin n → Set (PiLp p (fun _ : Fin n ↦ ℝ))}
    (hsub : ∀ j : Fin n, X j ⊆ X₀)
    (hdisj : Pairwise (fun i j : Fin n ↦ Disjoint (X i) (X j))) :
    sphereFamilyInterLp p X ⊆ sphereTupleInterLp p X₀ := by
  intro y hy
  rw [mem_sphereFamilyInterLp_iff] at hy
  choose x hx_mem hx_dist using hy
  refine ⟨x, ?_, fun j ↦ hsub j (hx_mem j), hx_dist⟩
  intro i j hij
  by_contra hne
  exact (hdisj hne).notMem_of_mem_left (hx_mem i) (hij ▸ hx_mem j)

lemma piLp_dist_eq_one_iff_rpow {q : ℝ} (hq : 1 ≤ q) {n : ℕ}
    {u v : PiLp (ENNReal.ofReal q) (fun _ : Fin n ↦ ℝ)} :
    Dist.dist u v = 1 ↔ ∑ i : Fin n, |u i - v i| ^ q = 1 := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq_pos.le]
    exact hq_pos
  rw [PiLp.dist_eq_sum hp_pos, ENNReal.toReal_ofReal hq_pos.le]
  have hsum_nn : 0 ≤ ∑ i : Fin n, |u i - v i| ^ q :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  constructor
  · intro h
    have hpow := congrArg (· ^ q) h
    have hrhs : (1 : ℝ) ^ q = 1 := Real.one_rpow q
    have hlhs : ((∑ i : Fin n, |u i - v i| ^ q) ^ (1 / q)) ^ q =
        ∑ i : Fin n, |u i - v i| ^ q := by
      rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    simpa only [Real.dist_eq, hrhs] using hlhs.symm.trans hpow
  · intro h
    simp only [Real.dist_eq, h, Real.one_rpow]

lemma piLp_norm_eq_sum_rpow {q : ℝ} (hq : 1 ≤ q) {n : ℕ}
    (u : PiLp (ENNReal.ofReal q) (fun _ : Fin n ↦ ℝ)) :
    ‖u‖ = (∑ i : Fin n, |u i| ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq_pos.le]
    exact hq_pos
  rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_ofReal hq_pos.le]
  simp [Real.norm_eq_abs]

/-- Any real `x` satisfies `(|x| ^ (a / b)) ^ b = (σ * x) ^ a` for an explicit sign
`σ ∈ {1, -1}`. -/
lemma abs_rpow_pow_denom {a b : ℕ} (hb : 0 < b) (x : ℝ) :
    ∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      (|x| ^ ((a : ℝ) / (b : ℝ))) ^ b = ((σ : ℝ) * x) ^ a := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpow : (|x| ^ ((a : ℝ) / (b : ℝ))) ^ b = |x| ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
      div_mul_cancel₀ _ hb_pos.ne', Real.rpow_natCast]
  by_cases hx : 0 ≤ x
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hpow, abs_of_nonneg hx]
    simp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hpow, abs_of_neg (lt_of_not_ge hx)]
    simp

/-- For any rational `q ≥ 1`, any subset `X₀ ⊆ PiLp (ENNReal.ofReal q) (Fin n → ℝ)` whose
underlying vectors have indexed algebraically independent coordinates over `ℚ` is unit-distance-free
in the `ℓ_q`-metric. -/
theorem unitDistFreeLp_of_indexedCoordsAlgIndep {q : ℚ} (hq : 1 ≤ q) {n : ℕ}
    [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {X₀ : Set (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃x₁ x₂ : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)⦄,
      x₁ ∈ X₀ → x₂ ∈ X₀ → Dist.dist x₁ x₂ ≠ 1 := by
  classical
  intro x₁ x₂ hx₁ hx₂ hd
  have hxeq : x₁ ≠ x₂ := fun h ↦ by simp [h] at hd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hxeq (Subsingleton.elim x₁ x₂)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [piLp_dist_eq_one_iff_rpow hqR] at hd
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have ha_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have ha : 0 < a := Int.natAbs_pos.mpr ha_pos.ne'
  have hb : 0 < b := q.den_nz.bot_lt
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hnum : (a : ℤ) = q.num := Int.natAbs_of_nonneg ha_pos.le
    rw [← Rat.num_div_den q]
    push_cast [← hnum]
    rfl
  have hd' : ∑ i : Fin n, |x₁ i - x₂ i| ^ ((a : ℝ) / (b : ℝ)) = 1 := by
    simpa only [hq_eq] using hd
  let i₀ : Fin n := ⟨0, hn⟩
  let T : Finset ℝ :=
    ((Finset.univ.erase i₀).image x₁) ∪ (Finset.univ.image x₂)
  have hT_card : T.card ≤ 2 * n - 1 := by
    have h1 : ((Finset.univ.erase i₀).image x₁ : Finset ℝ).card ≤ n - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have h2 : (Finset.univ.image x₂ : Finset ℝ).card ≤ n := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := fun i : Fin n ↦ x₂ i)
    exact (Finset.card_union_le _ _).trans (by omega)
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hx₁_rest : ∀ i : Fin n, i ≠ i₀ → x₁ i ∈ K := fun i hi ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ)
      (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
  have hx₂_all : ∀ i : Fin n, x₂ i ∈ K := fun i ↦
    IntermediateField.subset_adjoin ℚ (T : Set ℝ)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let t : Fin n → ℝ := fun i ↦ |x₁ i - x₂ i| ^ ((a : ℝ) / (b : ℝ))
  have ht_alg : ∀ i : Fin n, i ≠ i₀ → IsAlgebraic K (t i) := by
    intro i hi
    obtain ⟨σ, _, hσ⟩ := abs_rpow_pow_denom (a := a) hb (x₁ i - x₂ i)
    have hrhsK : ((σ : ℝ) * (x₁ i - x₂ i)) ^ a ∈ K :=
      K.pow_mem (K.mul_mem (K.algebraMap_mem σ) (K.sub_mem (hx₁_rest i hi) (hx₂_all i))) a
    let rK : K := ⟨((σ : ℝ) * (x₁ i - x₂ i)) ^ a, hrhsK⟩
    refine ⟨Polynomial.X ^ b - Polynomial.C rK, ?_, ?_⟩
    · intro h0
      have hd0 := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hd0
      omega
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change t i ^ b - ((σ : ℝ) * (x₁ i - x₂ i)) ^ a = 0
      dsimp only [t]
      rw [hσ, sub_self]
  let L : IntermediateField K ℝ :=
    IntermediateField.adjoin K (Set.image t (Finset.univ.erase i₀ : Finset (Fin n)))
  have hfin : FiniteDimensional K L := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    rcases hz with ⟨i, hi, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (ht_alg i (Finset.ne_of_mem_erase (Finset.mem_coe.mp hi)))
  have halg_KL : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hti₀_mem : t i₀ ∈ L := by
    have heq : t i₀ = 1 - ∑ i ∈ Finset.univ.erase i₀, t i := by
      have hsum := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)
      dsimp only [t] at hsum ⊢
      linarith [hd']
    rw [heq]
    refine L.sub_mem L.one_mem (L.sum_mem fun i hi ↦ ?_)
    exact IntermediateField.subset_adjoin K _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have hx₁₀_algL : IsAlgebraic L (x₁ i₀) := by
    obtain ⟨σ, hσ1, hσ⟩ := abs_rpow_pow_denom (a := a) hb (x₁ i₀ - x₂ i₀)
    have hσ_ne : σ ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
    have hlhsL : t i₀ ^ b ∈ L := L.pow_mem hti₀_mem b
    let lhsL : L := ⟨t i₀ ^ b, hlhsL⟩
    let σL : L := ⟨(σ : ℝ), (IntermediateField.algebraMap_mem L) ⟨(σ : ℝ), K.algebraMap_mem σ⟩⟩
    let x₂₀L : L := ⟨x₂ i₀, (IntermediateField.algebraMap_mem L) ⟨x₂ i₀, hx₂_all i₀⟩⟩
    let f : Polynomial L :=
      (Polynomial.C σL * (Polynomial.X - Polynomial.C x₂₀L)) ^ a - Polynomial.C lhsL
    have hne0 : σL ≠ 0 := by
      intro h
      have hR : (σ : ℝ) = 0 := congrArg Subtype.val h
      exact hσ_ne (Rat.cast_eq_zero.mp hR)
    have hf_lead : f.coeff a = σL ^ a := by
      let lin : Polynomial L := Polynomial.C σL * Polynomial.X - Polynomial.C (σL * x₂₀L)
      have hsub : f = lin ^ a - Polynomial.C lhsL := by
        simp only [f, lin, mul_sub, map_mul]
      rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero ha.ne', sub_zero]
      have hlin_deg : lin.natDegree = 1 := by
        rw [Polynomial.natDegree_sub_C]
        exact Polynomial.natDegree_C_mul_X _ hne0
      have hc1 : lin.coeff 1 = σL := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_eq_left rfl,
          Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero]
      have hlin_lead : lin.leadingCoeff = σL := by
        rw [Polynomial.leadingCoeff, hlin_deg, hc1]
      have hpow_deg : (lin ^ a).natDegree = a := by
        rw [Polynomial.natDegree_pow' (by rw [hlin_lead]; exact pow_ne_zero _ hne0),
          hlin_deg, mul_one]
      have hlead_pow : (lin ^ a).leadingCoeff = σL ^ a := by
        rw [Polynomial.leadingCoeff_pow, hlin_lead]
      rwa [Polynomial.leadingCoeff, hpow_deg] at hlead_pow
    have hf_ne : f ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial L ↦ p.coeff a) h0
      rw [hf_lead, Polynomial.coeff_zero] at hc
      have hr0 : (σ : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hσ_ne)
      exact hr0 (congrArg Subtype.val hc)
    refine ⟨f, hf_ne, ?_⟩
    simp only [f, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change ((σ : ℝ) * (x₁ i₀ - x₂ i₀)) ^ a - t i₀ ^ b = 0
    dsimp only [t]
    rw [hσ, sub_self]
  have hx₁₀_algK : IsAlgebraic K (x₁ i₀) := by
    have : Algebra.IsAlgebraic K L := halg_KL
    exact hx₁₀_algL.restrictScalars K
  have htr_le : Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ ((insert (x₁ i₀) T : Finset ℝ) : Set ℝ)) ≤
      (T.card : Cardinal) := by
    have hins : insert (x₁ i₀) T = T ∪ {x₁ i₀} := by ext x; simp [or_comm]
    rw [hins]
    exact trdeg_intermediateField_adjoin_union_le T {x₁ i₀} fun z hz ↦ by
      rw [Finset.mem_singleton] at hz
      subst hz
      exact hx₁₀_algK
  let P : Finset (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) := {x₁, x₂}
  have hP_card : P.card = 2 := Finset.card_pair hxeq
  have hPX : ∀ p ∈ P, p ∈ X₀ := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  let incl : ↥P × Fin n → ↥(WithLp.ofLp '' X₀) × Fin n :=
    fun r ↦ (⟨WithLp.ofLp r.1.1, ⟨r.1.1, hPX r.1.1 r.1.2, rfl⟩⟩, r.2)
  have hincl_inj : Function.Injective incl := by
    rintro ⟨⟨p₁, hp₁⟩, k₁⟩ ⟨⟨p₂, hp₂⟩, k₂⟩ h
    simp only [incl, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (WithLp.ofLp_injective _ (congrArg Subtype.val h.1))) h.2
  have hP_indep : AlgebraicIndependent ℚ (fun r : ↥P × Fin n ↦ r.1.1 r.2) :=
    hXi.comp incl hincl_inj
  have hP_mem : ∀ r : ↥P × Fin n, r.1.1 r.2 ∈
      IntermediateField.adjoin ℚ ((insert (x₁ i₀) T : Finset ℝ) : Set ℝ) := by
    rintro ⟨⟨p, hp⟩, i⟩
    refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Finset.mem_coe]
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · by_cases hi : i = i₀
      · subst hi; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hcard_le := natCard_le_trdeg_of_mem_intermediateField hP_indep hP_mem
  have hnc : Nat.card (↥P × Fin n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, hP_card, Fintype.card_fin]
  rw [hnc] at hcard_le
  have hlt : (T.card : Cardinal) < ((2 * n : ℕ) : Cardinal) := by
    exact_mod_cast (lt_of_le_of_lt hT_card (by omega : 2 * n - 1 < 2 * n))
  exact absurd (hcard_le.trans htr_le) (not_le_of_gt hlt)

end LpDefinitions

end Papers.arxiv_2607_19946
