module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "Some universal inequalities
   for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2604.11114v1,
   https://arxiv.org/abs/2604.11114v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11114.Defs
public import PaperLib.Analysis.Spectral.DirichletMaxMin.BerezinLiYau
public import PaperLib.Analysis.Spectral.DirichletMaxMin.HerschProtter
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Universal Dirichlet Eigenvalue Inequalities on Open Orthotopes (`arXiv:2604.11114`)

Universal upper and lower eigenvalue ratio inequalities on arbitrary open orthotopes in `ℝ^n`
(`n ≥ 1`), together with the inradius claim, the Berezin–Li–Yau covering-cardinality bound for
`n ≥ 2`, and explicit counterexamples to the dimension-one Gamma step and corner-inradius
assertion, proved under standard Lean axioms.

## Main declarations

* `claim_inradius_ge_half_r`: for a sorted symmetric open orthotope `R`, the scaled spectral
  radius satisfies `r / 2 < a 0 = inradius R`.
* `lemma3_1_orthotope`: universal upper bound `λ_k(R) ≤ lem3_1Const n * (k / l)^{2/n} * λ_l(R)`
  for every open orthotope `R ⊆ ℝ^n` (`n ≥ 1`) and `1 ≤ l ≤ k`.
* `lemma3_2_orthotope`: universal lower bound `lem3_2BetaConst n * (k / l)^{2/n} * λ_l(R) ≤ λ_k(R)`
  for every open orthotope `R ⊆ ℝ^n` (`n ≥ 1`) and `1 ≤ l ≤ k` whenever
  `lem3_2AlphaConst n * λ₁(R) < λ_l(R)`.
* `maximal_r_separated_card_ge`: Berezin–Li–Yau covering-cardinality lower bound `k ≤ S.card`
  in dimension `n ≥ 2`.
* `gamma_step_false_at_dim_one`: strict counterexample to the Gamma lower bound step at `n = 1`.
* `corner_inradius_counterexample`: strict counterexample to the corner-inradius inequality in
  dimension `n = 2`.
-/

public section

namespace Papers.arxiv_2604_11114

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace

/-! ### Private Lattice-Ellipsoid Helpers -/

section LatticeEllipsoidHelpers

private def ellipsoidSet {n : ℕ} (a : Fin n → ℝ) (lam : ℝ) : Set (Fin n → ℕ) :=
  {m : Fin n → ℕ | (∀ i, 0 < m i) ∧
    ∑ i : Fin n, ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤ lam}

private theorem finite_ellipsoidSet {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (lam : ℝ) :
    (ellipsoidSet a lam).Finite := by
  let M : Fin n → ℕ := fun i ↦
    Nat.floor (Real.sqrt (max lam 0) * (2 * a i) / Real.pi) + 1
  have hsub : ellipsoidSet a lam ⊆ Set.pi Set.univ fun i : Fin n ↦ Set.Iic (M i) := by
    intro m hm i _
    have hterm : ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤ max lam 0 := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ((m j : ℝ) * Real.pi / (2 * a j)) ^ 2 := fun j _ ↦ sq_nonneg _
      have hle_sum : ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤
          ∑ j : Fin n, ((m j : ℝ) * Real.pi / (2 * a j)) ^ 2 :=
        Finset.single_le_sum hnonneg (Finset.mem_univ i)
      exact hle_sum.trans (hm.2.trans (le_max_left lam 0))
    have hpos_i : 0 < a i := ha i
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcoeff_nonneg : 0 ≤ (m i : ℝ) * Real.pi / (2 * a i) := by positivity
    have hsqrt : (m i : ℝ) * Real.pi / (2 * a i) ≤ Real.sqrt (max lam 0) := by
      have := Real.sqrt_le_sqrt hterm
      rwa [Real.sqrt_sq hcoeff_nonneg] at this
    have hmi_le : (m i : ℝ) ≤ Real.sqrt (max lam 0) * (2 * a i) / Real.pi := by
      rw [le_div_iff₀ hpi]
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * a i)).mp hsqrt
      linarith
    have hlt : (m i : ℝ) < (M i : ℝ) := by
      dsimp only [M]
      push_cast
      exact hmi_le.trans_lt (Nat.lt_floor_add_one _)
    exact le_of_lt (Nat.cast_lt.mp hlt)
  exact (Set.Finite.pi fun i ↦ Set.finite_Iic (M i)).subset hsub

private theorem rpow_one_div_mul_nat {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ n = x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  simp [hn_ne]

private theorem rpow_one_div_sq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ ((1 : ℝ) / (n : ℝ))) ^ 2 = x ^ ((2 : ℝ) / (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num
  ring

private theorem four_le_lem3_1Const {n : ℕ} (hn : 1 ≤ n) : 4 ≤ lem3_1Const n := by
  rw [lem3_1Const_def]
  have hj : 1 < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 :=
    one_lt_besselJOrderZero_half_dim_sub_one hn
  have hsq : 1 ≤ Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by nlinarith
  linarith

private theorem lem3_2BetaConst_lt_three_div_64 {n : ℕ} (hn : 1 ≤ n) :
    lem3_2BetaConst n < 3 / 64 := by
  rw [lem3_2BetaConst_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hj := pi_div_two_le_besselJOrderZero_half_dim_sub_one hn
  have hsq : (Real.pi / 2) ^ 2 ≤ Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  have hden : (64 : ℝ) / 3 < 12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
    have h1 : 3 * Real.pi ^ 2 ≤ 12 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
      linarith
    have h2 : (64 : ℝ) / 3 < 3 * Real.pi ^ 2 := by nlinarith
    linarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private theorem lem3_2BetaConst_lt_one_fourth {n : ℕ} (hn : 1 ≤ n) :
    lem3_2BetaConst n < 1 / 4 :=
  (lem3_2BetaConst_lt_three_div_64 hn).trans (by norm_num)

private theorem div_step_sq_le {m p : ℕ} (hp : 2 ≤ p) :
    (((m - 1) / p + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + 4 / (p : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  by_cases hmp : m ≤ p
  · have hdiv : (m - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    simp only [zero_add, Nat.cast_one, one_pow, le_add_iff_nonneg_right]
    positivity
  · have hlt : p < m := Nat.lt_of_not_ge hmp
    have hmul : (m - 1) / p * p ≤ m := by
      have h1 : (m - 1) / p * p ≤ m - 1 := Nat.div_mul_le_self (m - 1) p
      omega
    have hq_le : (((m - 1) / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast hmul
    have h1_le : (1 : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
      rw [one_le_div hp_pos]
      exact_mod_cast hlt.le
    have hsum : (((m - 1) / p + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) / (p : ℝ)) := by
      push_cast
      linarith
    have hsq : (((m - 1) / p + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * ((m : ℝ) / (p : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    have hrew : (2 * ((m : ℝ) / (p : ℝ))) ^ 2 = 4 / (p : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
    linarith

private theorem orthotopeOpen_nonempty {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (Convex.orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨0, Convex.zero_mem_orthotopeOpen ha⟩

private theorem orthotopeOpen_eigenvalue_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletVariationalEigenvalue (Convex.orthotopeOpen a) k :=
  TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded
    (Convex.isBounded_orthotopeOpen a) (orthotopeOpen_nonempty ha) hk

end LatticeEllipsoidHelpers

/-! ### Inradius Claim on Sorted Symmetric Open Orthotopes -/

section InradiusClaim

/-- For a symmetric open orthotope `R = Convex.orthotopeOpen a` (`n ≥ 1`) with nondecreasing
positive semi-axes `a` and `1 ≤ l ≤ k`, setting
`r = (2 / √3) (l / k)^{1/n} / √(λ_l(R))`, one has `r / 2 < a 0` (where `a 0 = inradius R`). -/
theorem claim_inradius_ge_half_r {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hmono : Monotone a) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    ((2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) /
      Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l)) / 2 < a 0 := by
  have hhp := DirichletLaplacian.hersch_protter_dirichletVariationalEigenvalue_one
    (Convex.isBounded_orthotopeOpen a) (orthotopeOpen_nonempty ha) (Convex.convex_orthotopeOpen a)
  rw [inradius_orthotopeOpen_eq_zero_idx ha hmono] at hhp
  have hlam_mono : dirichletVariationalEigenvalue (Convex.orthotopeOpen a) 1 ≤
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l :=
    TauCeti.PDE.dirichletVariationalEigenvalue_mono (orthotopeOpen_nonempty ha) hl
  have hlam_pos : 0 < dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l :=
    orthotopeOpen_eigenvalue_pos ha hl
  have hsq_le : (Real.pi / (2 * a 0)) ^ 2 ≤
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l := by
    have hrew : (Real.pi / (2 * a 0)) ^ 2 = Real.pi ^ 2 / (4 * a 0 ^ 2) := by ring
    rw [hrew]
    exact hhp.trans hlam_mono
  have ha0_pos : 0 < a 0 := ha 0
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_le : Real.pi / (2 * a 0) ≤
      Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l) := by
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsqrt_pos : 0 < Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l) :=
    Real.sqrt_pos.mpr hlam_pos
  have hpi_div_le :
      Real.pi / (2 * Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l)) ≤
        a 0 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * a 0)).mp hsqrt_le
    linarith
  have hratio_le : ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hlk)
    have hlk_le : (l : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hlk)
    exact Real.rpow_le_one (by positivity) hlk_le (by positivity)
  have h2_div_sqrt3_lt_pi : 2 / Real.sqrt 3 < Real.pi := by
    have hsqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
      have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      simpa using this
    have hlt2 : 2 / Real.sqrt 3 < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact hlt2.trans_le Real.two_le_pi
  have hnum_lt : (2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) < Real.pi := by
    calc
      (2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
          ≤ (2 / Real.sqrt 3) * 1 :=
            mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = 2 / Real.sqrt 3 := mul_one _
      _ < Real.pi := h2_div_sqrt3_lt_pi
  calc
    ((2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) /
        Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l)) / 2
        = ((2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) /
            (2 * Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l)) := by ring
    _ < Real.pi / (2 * Real.sqrt (dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l)) :=
        div_lt_div_of_pos_right hnum_lt (by positivity)
    _ ≤ a 0 := hpi_div_le

end InradiusClaim

/-! ### Universal Eigenvalue Inequalities on Open Orthotopes -/

section OrthotopeUniversalInequalities

private theorem lemma3_1_orthotopeOpen {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    dirichletVariationalEigenvalue (Convex.orthotopeOpen a) k ≤
      lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let R : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen a
  have hbd := Convex.isBounded_orthotopeOpen a
  have hne := orthotopeOpen_nonempty ha
  have hk : 1 ≤ k := hl.trans hlk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hratio_ge : (1 : ℝ) ≤ (k : ℝ) / (l : ℝ) :=
    (one_le_div hl_pos).mpr (Nat.cast_le.mpr hlk)
  let x : ℝ := ((k : ℝ) / (l : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
  have hx_ge : 1 ≤ x := Real.one_le_rpow hratio_ge (by positivity)
  let q : ℕ := Nat.ceil x
  have hx_le_q : x ≤ (q : ℝ) := Nat.le_ceil x
  have hq_ge : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : x ≤ (0 : ℝ) := by simpa [h0] using hx_le_q
    linarith)
  have hq_lt_two_x : (q : ℝ) < 2 * x := by
    have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hk_le_lq : k ≤ l * q ^ n := by
    have hpow : (k : ℝ) / (l : ℝ) ≤ (q : ℝ) ^ n := by
      calc
        (k : ℝ) / (l : ℝ) = x ^ n := (rpow_one_div_mul_nat (by positivity) hn).symm
        _ ≤ (q : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hx_le_q n
    have hmul : (k : ℝ) ≤ (l : ℝ) * (q : ℝ) ^ n := by
      have := (div_le_iff₀ hl_pos).mp hpow
      linarith
    exact_mod_cast hmul
  let lam_l : ℝ := dirichletVariationalEigenvalue R l
  have hl_le_card : l ≤ (ellipsoidSet a lam_l).ncard := by
    have h1 : l ≤ dirichletCountingLe R lam_l :=
      (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded
        hbd hne hl lam_l).mp le_rfl
    rwa [dirichletCountingLe_orthotopeOpen_eq_ncard ha lam_l] at h1
  let Φ : (Fin n → ℕ) × (Fin n → Fin q) → (Fin n → ℕ) :=
    fun p i ↦ q * (p.1 i - 1) + (p.2 i).1 + 1
  have hΦ_maps : MapsTo Φ (ellipsoidSet a lam_l ×ˢ (Set.univ : Set (Fin n → Fin q)))
      (ellipsoidSet a ((q : ℝ) ^ 2 * lam_l)) := by
    rintro ⟨m, r⟩ ⟨hm, _⟩
    refine ⟨fun i ↦ Nat.succ_pos _, ?_⟩
    have hterm : ∀ i : Fin n,
        ((Φ (m, r) i : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤
          (q : ℝ) ^ 2 * ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
      intro i
      have hmi : 1 ≤ m i := hm.1 i
      have hri : (r i).1 + 1 ≤ q := Nat.succ_le_of_lt (r i).isLt
      have hnat : Φ (m, r) i ≤ q * m i := by
        dsimp only [Φ]
        calc
          q * (m i - 1) + (r i).1 + 1 = q * (m i - 1) + ((r i).1 + 1) := by omega
          _ ≤ q * (m i - 1) + q := Nat.add_le_add_left hri _
          _ = q * (m i - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = q * m i := by rw [Nat.sub_add_cancel hmi]
      have hreal : (Φ (m, r) i : ℝ) ≤ (q : ℝ) * (m i : ℝ) := by exact_mod_cast hnat
      have ha_pos : 0 < a i := ha i
      have hpi : 0 < Real.pi := Real.pi_pos
      have hdiv : (Φ (m, r) i : ℝ) * Real.pi / (2 * a i) ≤
          (q : ℝ) * ((m i : ℝ) * Real.pi / (2 * a i)) := by
        have hmul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ Real.pi / (2 * a i) by positivity)
        calc
          (Φ (m, r) i : ℝ) * Real.pi / (2 * a i)
              = (Φ (m, r) i : ℝ) * (Real.pi / (2 * a i)) := by ring
          _ ≤ (q : ℝ) * (m i : ℝ) * (Real.pi / (2 * a i)) := hmul
          _ = (q : ℝ) * ((m i : ℝ) * Real.pi / (2 * a i)) := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
      simpa [mul_pow] using hsq
    calc
      ∑ i : Fin n, ((Φ (m, r) i : ℝ) * Real.pi / (2 * a i)) ^ 2
          ≤ ∑ i : Fin n, (q : ℝ) ^ 2 * ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (q : ℝ) ^ 2 * ∑ i : Fin n, ((m i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ (q : ℝ) ^ 2 * lam_l := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg _)
  have hΦ_inj : InjOn Φ (ellipsoidSet a lam_l ×ˢ (Set.univ : Set (Fin n → Fin q))) := by
    rintro ⟨m₁, r₁⟩ ⟨hm₁, _⟩ ⟨m₂, r₂⟩ ⟨hm₂, _⟩ hEq
    have hq_pos : 0 < q := by omega
    have hcoord : ∀ i : Fin n, m₁ i = m₂ i ∧ r₁ i = r₂ i := by
      intro i
      have hi := congr_fun hEq i
      dsimp only [Φ] at hi
      have hlin : q * (m₁ i - 1) + (r₁ i).1 = q * (m₂ i - 1) + (r₂ i).1 := by omega
      have hdiv_eq : m₁ i - 1 = m₂ i - 1 := by
        have h1 : (q * (m₁ i - 1) + (r₁ i).1) / q = m₁ i - 1 := by
          rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (r₁ i).isLt, add_zero]
        have h2 : (q * (m₂ i - 1) + (r₂ i).1) / q = m₂ i - 1 := by
          rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (r₂ i).isLt, add_zero]
        rw [← h1, hlin, h2]
      have hmod_eq : (r₁ i).1 = (r₂ i).1 := by
        have h1 : (q * (m₁ i - 1) + (r₁ i).1) % q = (r₁ i).1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r₁ i).isLt]
        have h2 : (q * (m₂ i - 1) + (r₂ i).1) % q = (r₂ i).1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r₂ i).isLt]
        rw [← h1, hlin, h2]
      have hm1 : 0 < m₁ i := hm₁.1 i
      have hm2 : 0 < m₂ i := hm₂.1 i
      exact ⟨by omega, Fin.ext hmod_eq⟩
    exact Prod.ext (funext fun i ↦ (hcoord i).1) (funext fun i ↦ (hcoord i).2)
  have hcard_le : (ellipsoidSet a lam_l).ncard * q ^ n ≤
      (ellipsoidSet a ((q : ℝ) ^ 2 * lam_l)).ncard := by
    have huniv : (Set.univ : Set (Fin n → Fin q)).ncard = q ^ n := by
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
    have hprod : (ellipsoidSet a lam_l ×ˢ (Set.univ : Set (Fin n → Fin q))).ncard =
        (ellipsoidSet a lam_l).ncard * q ^ n := by
      rw [Set.ncard_prod, huniv]
    rw [← hprod, ← hΦ_inj.ncard_image]
    exact Set.ncard_le_ncard hΦ_maps.image_subset (finite_ellipsoidSet ha _)
  have hk_le_count : k ≤ dirichletCountingLe R ((q : ℝ) ^ 2 * lam_l) := by
    rw [dirichletCountingLe_orthotopeOpen_eq_ncard ha _]
    exact hk_le_lq.trans ((Nat.mul_le_mul_right (q ^ n) hl_le_card).trans hcard_le)
  have hlam_k_le : dirichletVariationalEigenvalue R k ≤ (q : ℝ) ^ 2 * lam_l :=
    (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded
      hbd hne hk _).mpr hk_le_count
  have hlam_l_nonneg : 0 ≤ lam_l :=
    (TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hl).le
  have hq_sq_le : (q : ℝ) ^ 2 ≤ 4 * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
    have hsq : (q : ℝ) ^ 2 ≤ (2 * x) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq_lt_two_x.le 2
    calc
      (q : ℝ) ^ 2 ≤ 4 * x ^ 2 := by linarith
      _ = 4 * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
            rw [rpow_one_div_sq (by positivity) n]
  calc
    dirichletVariationalEigenvalue R k
        ≤ (q : ℝ) ^ 2 * lam_l := hlam_k_le
    _ ≤ (4 * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) * lam_l :=
        mul_le_mul_of_nonneg_right hq_sq_le hlam_l_nonneg
    _ ≤ (lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) * lam_l := by
        have hconst := four_le_lem3_1Const hn
        have hrpow_nonneg : 0 ≤ ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst hrpow_nonneg) hlam_l_nonneg

/-- Universal upper eigenvalue comparison on arbitrary open orthotopes: for `n ≥ 1`, any open
orthotope `R ⊆ ℝ^n`, and `1 ≤ l ≤ k`,
`λ_k(R) ≤ lem3_1Const n * (k / l)^{2/n} * λ_l(R)`. -/
theorem lemma3_1_orthotope {n : ℕ} (hn : 1 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOpenOrthotope R)
    {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    dirichletVariationalEigenvalue R k ≤
      lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue R l := by
  obtain ⟨e, a, ha, he⟩ := (isOpenOrthotope_iff R).mp hR
  rw [← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R k,
    ← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R l, he]
  exact lemma3_1_orthotopeOpen hn ha hl hlk

private theorem lemma3_2_orthotopeOpen {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hgt : lem3_2AlphaConst n * dirichletVariationalEigenvalue (Convex.orthotopeOpen a) 1 <
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l) :
    lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue (Convex.orthotopeOpen a) l ≤
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) k := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let R : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen a
  have hbd := Convex.isBounded_orthotopeOpen a
  have hne := orthotopeOpen_nonempty ha
  have hk : 1 ≤ k := hl.trans hlk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hlam1_pos : 0 < dirichletVariationalEigenvalue R 1 := orthotopeOpen_eigenvalue_pos ha le_rfl
  have hlaml_pos : 0 < dirichletVariationalEigenvalue R l := orthotopeOpen_eigenvalue_pos ha hl
  have hlamk_pos : 0 < dirichletVariationalEigenvalue R k := orthotopeOpen_eigenvalue_pos ha hk
  by_cases hsmall : (k : ℝ) / (l : ℝ) < (2 : ℝ) ^ n
  · have hrpow_le : ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 4 := by
      have h1 : ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
          ((2 : ℝ) ^ n) ^ ((2 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsmall.le (by positivity)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((2 : ℝ) ^ n) ^ ((2 : ℝ) / (n : ℝ)) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 := by field_simp [hn_ne]
        rw [hexp]
        norm_num
      exact h1.trans_eq h2
    have hbeta_le : lem3_2BetaConst n ≤ 1 / 4 := (lem3_2BetaConst_lt_one_fourth hn).le
    have hmono : dirichletVariationalEigenvalue R l ≤ dirichletVariationalEigenvalue R k :=
      TauCeti.PDE.dirichletVariationalEigenvalue_mono hne hlk
    calc
      lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue R l
          ≤ (1 / 4) * 4 * dirichletVariationalEigenvalue R l := by
            have hmul := mul_le_mul hbeta_le hrpow_le (by positivity) (by norm_num)
            exact mul_le_mul_of_nonneg_right hmul hlaml_pos.le
      _ = dirichletVariationalEigenvalue R l := by ring
      _ ≤ dirichletVariationalEigenvalue R k := hmono
  · push Not at hsmall
    let x : ℝ := ((k : ℝ) / (l : ℝ)) ^ ((1 : ℝ) / (n : ℝ))
    have hx_ge_two : 2 ≤ x := by
      have h1 : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) ≤ x :=
        Real.rpow_le_rpow (by positivity) hsmall (by positivity)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        simp [hn_ne]
      exact h2 ▸ h1
    let p : ℕ := Nat.floor x
    have hp_ge : 2 ≤ p := Nat.le_floor hx_ge_two
    have hp_pos : 0 < p := by omega
    have hp_le_x : (p : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_two_p : x < 2 * (p : ℝ) := by
      have h1 := Nat.lt_floor_add_one x
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos
      linarith
    have hlp_le_k : l * p ^ n ≤ k := by
      have hpow : (p : ℝ) ^ n ≤ (k : ℝ) / (l : ℝ) := by
        calc
          (p : ℝ) ^ n ≤ x ^ n := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_x n
          _ = (k : ℝ) / (l : ℝ) := rpow_one_div_mul_nat (by positivity) hn
      have hmul : (l : ℝ) * (p : ℝ) ^ n ≤ (k : ℝ) := by
        have := (le_div_iff₀ hl_pos).mp hpow
        linarith
      exact_mod_cast hmul
    let lam_k : ℝ := dirichletVariationalEigenvalue R k
    let lam_1 : ℝ := dirichletVariationalEigenvalue R 1
    let lam' : ℝ := lam_1 + 4 / (p : ℝ) ^ 2 * lam_k
    let Θ : (Fin n → ℕ) → (Fin n → ℕ) × (Fin n → Fin p) :=
      fun m' ↦ (fun i ↦ (m' i - 1) / p + 1,
        fun i ↦ ⟨(m' i - 1) % p, Nat.mod_lt _ hp_pos⟩)
    have hΘ_maps : MapsTo Θ (ellipsoidSet a lam_k)
        (ellipsoidSet a lam' ×ˢ (Set.univ : Set (Fin n → Fin p))) := by
      intro m' hm'
      refine ⟨⟨fun i ↦ Nat.succ_pos _, ?_⟩, Set.mem_univ _⟩
      have hterm : ∀ i : Fin n,
          ((((m' i - 1) / p + 1 : ℕ) : ℝ) * Real.pi / (2 * a i)) ^ 2 ≤
            (Real.pi / (2 * a i)) ^ 2 +
              4 / (p : ℝ) ^ 2 * ((m' i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
        intro i
        have hstep := div_step_sq_le (m := m' i) hp_ge
        have hmul := mul_le_mul_of_nonneg_right hstep
          (sq_nonneg (Real.pi / (2 * a i)))
        calc
          ((((m' i - 1) / p + 1 : ℕ) : ℝ) * Real.pi / (2 * a i)) ^ 2
              = (((m' i - 1) / p + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (2 * a i)) ^ 2 := by ring
          _ ≤ (1 + 4 / (p : ℝ) ^ 2 * (m' i : ℝ) ^ 2) * (Real.pi / (2 * a i)) ^ 2 := hmul
          _ = (Real.pi / (2 * a i)) ^ 2 +
                4 / (p : ℝ) ^ 2 * ((m' i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by ring
      calc
        ∑ i : Fin n, ((((m' i - 1) / p + 1 : ℕ) : ℝ) * Real.pi / (2 * a i)) ^ 2
            ≤ ∑ i : Fin n, ((Real.pi / (2 * a i)) ^ 2 +
                4 / (p : ℝ) ^ 2 * ((m' i : ℝ) * Real.pi / (2 * a i)) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin n, (Real.pi / (2 * a i)) ^ 2) +
              4 / (p : ℝ) ^ 2 * ∑ i : Fin n, ((m' i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = lam_1 + 4 / (p : ℝ) ^ 2 * ∑ i : Fin n, ((m' i : ℝ) * Real.pi / (2 * a i)) ^ 2 := by
              rw [← dirichletVariationalEigenvalue_orthotopeOpen_one ha]
        _ ≤ lam_1 + 4 / (p : ℝ) ^ 2 * lam_k :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hm'.2 (by positivity))
    have hΘ_inj : InjOn Θ (ellipsoidSet a lam_k) := by
      intro m₁ hm₁ m₂ hm₂ hEq
      funext i
      have hq_eq : (m₁ i - 1) / p = (m₂ i - 1) / p := by
        have h1 := congr_fun (congr_arg Prod.fst hEq) i
        dsimp only [Θ] at h1
        omega
      have hr_eq : (m₁ i - 1) % p = (m₂ i - 1) % p := by
        have h2 := congr_fun (congr_arg Prod.snd hEq) i
        dsimp only [Θ] at h2
        exact congr_arg Fin.val h2
      have hsub_eq : m₁ i - 1 = m₂ i - 1 := by
        rw [← Nat.div_add_mod (m₁ i - 1) p, ← Nat.div_add_mod (m₂ i - 1) p, hq_eq, hr_eq]
      have hm1 : 0 < m₁ i := hm₁.1 i
      have hm2 : 0 < m₂ i := hm₂.1 i
      omega
    have hk_le_card : k ≤ (ellipsoidSet a lam_k).ncard := by
      have h1 : k ≤ dirichletCountingLe R lam_k :=
        (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded
          hbd hne hk lam_k).mp le_rfl
      rwa [dirichletCountingLe_orthotopeOpen_eq_ncard ha lam_k] at h1
    have hcard_bound : (ellipsoidSet a lam_k).ncard ≤ (ellipsoidSet a lam').ncard * p ^ n := by
      have huniv : (Set.univ : Set (Fin n → Fin p)).ncard = p ^ n := by
        rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      have hprod : (ellipsoidSet a lam' ×ˢ (Set.univ : Set (Fin n → Fin p))).ncard =
          (ellipsoidSet a lam').ncard * p ^ n := by
        rw [Set.ncard_prod, huniv]
      rw [← hprod, ← hΘ_inj.ncard_image]
      exact Set.ncard_le_ncard hΘ_maps.image_subset
        ((finite_ellipsoidSet ha lam').prod Set.finite_univ)
    have hl_le_count : l ≤ dirichletCountingLe R lam' := by
      have hmul : l * p ^ n ≤ (ellipsoidSet a lam').ncard * p ^ n :=
        hlp_le_k.trans (hk_le_card.trans hcard_bound)
      have hle : l ≤ (ellipsoidSet a lam').ncard :=
        Nat.le_of_mul_le_mul_right hmul (pow_pos hp_pos n)
      rwa [dirichletCountingLe_orthotopeOpen_eq_ncard ha lam']
    have hlaml_le : dirichletVariationalEigenvalue R l ≤ lam_1 + 4 / (p : ℝ) ^ 2 * lam_k :=
      (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded
        hbd hne hl lam').mpr hl_le_count
    have h4_lam1_lt : 4 * lam_1 < dirichletVariationalEigenvalue R l := by
      have h4 := four_le_lem3_2AlphaConst hn
      have hmul := mul_le_mul_of_nonneg_right h4 hlam1_pos.le
      exact hmul.trans_lt hgt
    have hthree_fourths : (3 / 4 : ℝ) * dirichletVariationalEigenvalue R l ≤
        4 / (p : ℝ) ^ 2 * lam_k := by
      linarith
    have hrpow_le_four_p_sq :
        ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 4 * (p : ℝ) ^ 2 := by
      have hsq : x ^ 2 ≤ (2 * (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hx_lt_two_p.le 2
      calc
        ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) = x ^ 2 :=
          (rpow_one_div_sq (by positivity) n).symm
        _ ≤ 4 * (p : ℝ) ^ 2 := by linarith
    have hp_sq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hdiv_le : 4 / (p : ℝ) ^ 2 ≤ 16 / ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
      have hrpow_pos : 0 < ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by positivity
      rw [div_le_div_iff₀ hp_sq_pos hrpow_pos]
      linarith
    have h3_64 : (3 / 64 : ℝ) * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue R l ≤ lam_k := by
      have h1 : (3 / 4 : ℝ) * dirichletVariationalEigenvalue R l ≤
          16 / ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) * lam_k :=
        hthree_fourths.trans (mul_le_mul_of_nonneg_right hdiv_le hlamk_pos.le)
      have hrpow_pos : 0 < ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hrpow_pos.le
      have hrew : (16 / ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) * lam_k) *
          ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) = 16 * lam_k := by
        field_simp [hrpow_pos.ne']
      rw [hrew] at h2
      linarith
    have hbeta_le : lem3_2BetaConst n ≤ 3 / 64 := (lem3_2BetaConst_lt_three_div_64 hn).le
    calc
      lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue R l
          ≤ (3 / 64 : ℝ) * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
              dirichletVariationalEigenvalue R l := by
            have hrpow_nonneg : 0 ≤ ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbeta_le hrpow_nonneg) hlaml_pos.le
      _ ≤ lam_k := h3_64

/-- Universal lower eigenvalue comparison on arbitrary open orthotopes above the spectral
threshold: for `n ≥ 1`, any open orthotope `R ⊆ ℝ^n`, and `1 ≤ l ≤ k`, if
`lem3_2AlphaConst n * λ₁(R) < λ_l(R)`, then
`lem3_2BetaConst n * (k / l)^{2/n} * λ_l(R) ≤ λ_k(R)`. -/
theorem lemma3_2_orthotope {n : ℕ} (hn : 1 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))} (hR : IsOpenOrthotope R)
    {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hgt : lem3_2AlphaConst n * dirichletVariationalEigenvalue R 1 <
      dirichletVariationalEigenvalue R l) :
    lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue R l ≤
      dirichletVariationalEigenvalue R k := by
  obtain ⟨e, a, ha, he⟩ := (isOpenOrthotope_iff R).mp hR
  rw [← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R 1,
    ← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R l, he] at hgt
  rw [← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R k,
    ← DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e R l, he]
  exact lemma3_2_orthotopeOpen hn ha hl hlk hgt

end OrthotopeUniversalInequalities

/-! ### Covering-Cardinality Bound in Dimension `n ≥ 2` and Source Counterexamples -/

section CoveringAndCounterexamples

private theorem volume_real_unitBall_eq (n : ℕ) [NeZero n] :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  exact ENNReal.toReal_ofReal (by positivity)

private theorem volume_real_ball_eq {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.real, EuclideanSpace.volume_ball, volume_real_unitBall_eq]
  simp only [Fintype.card_fin]
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]

private theorem one_le_Gamma_half_add_one : ∀ {n : ℕ}, 2 ≤ n → 1 ≤ Real.Gamma ((n : ℝ) / 2 + 1)
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, _ => by
      have harg : ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 := by norm_num
      rw [harg, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
  | 3, _ => by
      have harg : ((3 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := by norm_num
      rw [harg, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsq : (1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * (1 / 2 : ℝ) * Real.sqrt Real.pi) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
        have hpi := Real.pi_gt_three
        nlinarith
      have hnonneg : 0 ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) * Real.sqrt Real.pi := by positivity
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq zero_le_one, Real.sqrt_sq hnonneg] at this
      linarith
  | n + 4, _ => by
      have ih := one_le_Gamma_half_add_one (n := n + 2) (by omega)
      have harg : ((n + 4 : ℕ) : ℝ) / 2 + 1 = (((n + 2 : ℕ) : ℝ) / 2 + 1) + 1 := by
        push_cast
        ring
      rw [harg, Real.Gamma_add_one (by positivity)]
      have hfac : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / 2 + 1 := by
        have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      nlinarith

private theorem berezin_gamma_factor_ge {n : ℕ} (hn : 2 ≤ n) :
    2 / Real.sqrt 3 ≤
      2 * Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) *
        Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hGamma_ge : 1 ≤ Real.Gamma ((n : ℝ) / 2 + 1) := one_le_Gamma_half_add_one hn
  have hGamma_rpow : 1 ≤ Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.one_le_rpow hGamma_ge (by positivity)
  have hfrac : (1 : ℝ) / 3 ≤ (n : ℝ) / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hsqrt : 1 / Real.sqrt 3 ≤ Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) := by
    have := Real.sqrt_le_sqrt hfrac
    simpa [Real.sqrt_div zero_le_one, Real.sqrt_one] using this
  calc
    2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) * 1 := by ring
    _ ≤ 2 * Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) *
          Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul h1 hGamma_rpow zero_le_one (by positivity)

/-- Covering-cardinality lower bound from Berezin–Li–Yau in dimension `n ≥ 2`: if `R ⊆ ℝ^n` is a
nonempty bounded open set, `1 ≤ k`, `1 ≤ l`,
`r = (2 / √3) (l / k)^{1/n} / √(λ_l(R))`, and a finite set `S` covers `R` by open balls of radius
`r` (as holds for any maximal `r`-separated subset of `R`), then `(k : ℝ) ≤ S.card`. -/
theorem maximal_r_separated_card_ge {n : ℕ} (hn : 2 ≤ n)
    {R : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (R : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (R : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {r : ℝ}
    (hr : r = (2 / Real.sqrt 3) * ((l : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) /
      Real.sqrt (dirichletVariationalEigenvalue R l))
    {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hcov : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin n))), ∃ y ∈ S, dist x y < r) :
    (k : ℝ) ≤ S.card := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hlam_pos : 0 < dirichletVariationalEigenvalue R l :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hl
  have hsqrt_lam_pos : 0 < Real.sqrt (dirichletVariationalEigenvalue R l) :=
    Real.sqrt_pos.mpr hlam_pos
  have hr_pos : 0 < r := by
    rw [hr]
    positivity
  have hvolR_ne_top : volume (R : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
    hbd.measure_lt_top.ne
  have hvolR_pos : 0 < volume.real (R : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (R.isOpen.measure_pos volume hne).ne' hvolR_ne_top
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_eq : ω = Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    volume_real_unitBall_eq n
  have hGamma_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hω_pos : 0 < ω := by
    rw [hω_eq]
    have hpi := Real.pi_pos
    positivity
  have hsub : (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ y ∈ S, Metric.ball y r := by
    intro x hx
    obtain ⟨y, hyS, hdist⟩ := hcov x hx
    exact Set.mem_biUnion hyS (Metric.mem_ball.mpr hdist)
  have hvol_le_sum : volume.real (R : Set (EuclideanSpace ℝ (Fin n))) ≤
      (S.card : ℝ) * ω * r ^ n := by
    have h1 : volume (R : Set (EuclideanSpace ℝ (Fin n))) ≤
        ∑ y ∈ S, volume (Metric.ball y r) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le S fun y ↦ Metric.ball y r)
    have hfin : ∀ y ∈ S, volume (Metric.ball y r) ≠ ⊤ := fun y _ ↦
      Metric.isBounded_ball.measure_lt_top.ne
    have hsum_ne_top : (∑ y ∈ S, volume (Metric.ball y r)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr hfin
    have h2 : volume.real (R : Set (EuclideanSpace ℝ (Fin n))) ≤
        ∑ y ∈ S, volume.real (Metric.ball y r) := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_mono hsum_ne_top h1
    calc
      volume.real (R : Set (EuclideanSpace ℝ (Fin n)))
          ≤ ∑ y ∈ S, volume.real (Metric.ball y r) := h2
      _ = ∑ _y ∈ S, r ^ n * ω :=
            Finset.sum_congr rfl fun y _ ↦ volume_real_ball_eq y hr_pos.le
      _ = (S.card : ℝ) * ω * r ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have hbly := DirichletLaplacian.berezin_li_yau_dirichletVariationalEigenvalue hbd hne hl
  have hC_pos : 0 < (2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2) := by
    have hpi := Real.pi_pos
    positivity
  have hbly_pow :
      (((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2)) *
        ((l : ℝ) / (ω * volume.real (R : Set (EuclideanSpace ℝ (Fin n))))) ≤
      dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hbly (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    rw [Real.mul_rpow hC_pos.le (by positivity), ← Real.rpow_mul (by positivity)] at hpow
    have hexp : ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by
      field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  have hr_pow : r ^ n =
      (2 / Real.sqrt 3) ^ n * ((l : ℝ) / (k : ℝ)) /
        dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) := by
    rw [hr, div_pow, mul_pow, rpow_one_div_mul_nat (by positivity) hn1]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
    congr 1
    ring
  have hfactor_le :
      (2 / Real.sqrt 3) ^ n * ω ^ 2 ≤
        ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) := by
    have hbase := berezin_gamma_factor_ge hn
    have hbase_pow : (2 / Real.sqrt 3) ^ n ≤
        (2 * Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) *
          Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    have hRHS_eq :
        (2 * Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) *
          Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ))) ^ n =
        2 ^ n * ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) *
          Real.Gamma ((n : ℝ) / 2 + 1) ^ 2 := by
      rw [mul_pow, mul_pow]
      have hsqrt_pow : Real.sqrt ((n : ℝ) / ((n : ℝ) + 2)) ^ n =
          ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      have hG_pow : (Real.Gamma ((n : ℝ) / 2 + 1) ^ ((2 : ℝ) / (n : ℝ))) ^ n =
          Real.Gamma ((n : ℝ) / 2 + 1) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hGamma_pos.le]
        have hexp : ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hn_pos.ne']
        rw [hexp]
        norm_cast
      rw [hsqrt_pow, hG_pow]
    rw [hRHS_eq] at hbase_pow
    have hω_sq : ω ^ 2 = Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) ^ 2 := by
      rw [hω_eq, div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have hC_pow : ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) =
        2 ^ n * Real.pi ^ n * ((n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) := by
      have hrew : (2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2) =
          (2 * Real.pi) ^ 2 * ((n : ℝ) / ((n : ℝ) + 2)) := by ring
      rw [hrew, Real.mul_rpow (sq_nonneg _) (by positivity)]
      have h2pi_pos : 0 ≤ 2 * Real.pi := by positivity
      have h2pi : ((2 * Real.pi) ^ 2) ^ ((n : ℝ) / 2) = 2 ^ n * Real.pi ^ n := by
        rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul h2pi_pos]
        have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_natCast, mul_pow]
      rw [h2pi]
    rw [hω_sq, hC_pow]
    have hpi_pow_pos : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
    have hG_sq_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) ^ 2 := sq_pos_of_pos hGamma_pos
    rw [mul_div_assoc', div_le_iff₀ hG_sq_pos]
    have hmul := mul_le_mul_of_nonneg_right hbase_pow hpi_pow_pos.le
    linarith
  have hlam_pow_pos : 0 < dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlam_pos _
  have hstep1 : volume.real (R : Set (EuclideanSpace ℝ (Fin n))) *
      dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) * (k : ℝ) ≤
      (S.card : ℝ) * ω * (2 / Real.sqrt 3) ^ n * (l : ℝ) := by
    rw [hr_pow] at hvol_le_sum
    have h1 := (le_div_iff₀ hlam_pow_pos).mp (by
      calc
        volume.real (R : Set (EuclideanSpace ℝ (Fin n)))
            ≤ (S.card : ℝ) * ω *
                ((2 / Real.sqrt 3) ^ n * ((l : ℝ) / (k : ℝ)) /
                  dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2)) := hvol_le_sum
        _ = ((S.card : ℝ) * ω * (2 / Real.sqrt 3) ^ n * ((l : ℝ) / (k : ℝ))) /
              dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) := by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    have hrew : (S.card : ℝ) * ω * (2 / Real.sqrt 3) ^ n * ((l : ℝ) / (k : ℝ)) * (k : ℝ) =
        (S.card : ℝ) * ω * (2 / Real.sqrt 3) ^ n * (l : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hrew] at h2
    exact h2
  have hstep2 :
      ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (l : ℝ) * (k : ℝ) ≤
      (S.card : ℝ) * ω ^ 2 * (2 / Real.sqrt 3) ^ n * (l : ℝ) := by
    have h1 :
        ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (l : ℝ) ≤
        ω * volume.real (R : Set (EuclideanSpace ℝ (Fin n))) *
          dirichletVariationalEigenvalue R l ^ ((n : ℝ) / 2) := by
      have hden_pos : 0 < ω * volume.real (R : Set (EuclideanSpace ℝ (Fin n))) := by positivity
      have := mul_le_mul_of_nonneg_right hbly_pow hden_pos.le
      have hrew : ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) *
            ((l : ℝ) / (ω * volume.real (R : Set (EuclideanSpace ℝ (Fin n))))) *
            (ω * volume.real (R : Set (EuclideanSpace ℝ (Fin n)))) =
          ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (l : ℝ) := by
        field_simp [hden_pos.ne']
      rw [hrew] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
    have h3 := mul_le_mul_of_nonneg_left hstep1 hω_pos.le
    linarith
  have hC_pow_pos : 0 < ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos hC_pos _
  have hstep3 :
      ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (k : ℝ) ≤
      ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (S.card : ℝ) := by
    have hcancel_l :
        ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (k : ℝ) ≤
        (S.card : ℝ) * ((2 / Real.sqrt 3) ^ n * ω ^ 2) := by
      have hrew1 : ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) *
            (k : ℝ) * (l : ℝ) ≤
          (S.card : ℝ) * ((2 / Real.sqrt 3) ^ n * ω ^ 2) * (l : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hrew1 hl_pos
    calc
      ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (k : ℝ)
          ≤ (S.card : ℝ) * ((2 / Real.sqrt 3) ^ n * ω ^ 2) := hcancel_l
      _ ≤ (S.card : ℝ) * ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg _)
      _ = ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) ^ ((n : ℝ) / 2) * (S.card : ℝ) := by
          ring
  exact le_of_mul_le_mul_left hstep3 hC_pow_pos

/-- Counterexample showing that the dimension-dependent Gamma lower bound
`2 (n / (n + 2))^{1/2} Γ(n / 2 + 1)^{2/n} ≥ 2 / √3` fails in dimension one
(since `Γ(3 / 2) = √π / 2 < 1`). -/
theorem gamma_step_false_at_dim_one :
    2 * ((1 : ℝ) / (2 + 1)) ^ (1 / 2 : ℝ) * Real.Gamma ((1 : ℝ) / 2 + 1) ^ (2 / (1 : ℝ)) <
      2 / Real.sqrt 3 := by
  have hGamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow1 : ((1 : ℝ) / (2 + 1)) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 3 := by
    rw [show (1 : ℝ) / (2 + 1) = 1 / 3 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hpow2 : Real.Gamma ((1 : ℝ) / 2 + 1) ^ (2 / (1 : ℝ)) = Real.pi / 4 := by
    rw [hGamma, div_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
      Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hpow1, hpow2]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpos : 0 < 2 / Real.sqrt 3 := by positivity
  calc
    2 * (1 / Real.sqrt 3) * (Real.pi / 4) = (2 / Real.sqrt 3) * (Real.pi / 4) := by ring
    _ < (2 / Real.sqrt 3) * 1 := by
        exact mul_lt_mul_of_pos_left (by linarith) hpos
    _ = 2 / Real.sqrt 3 := mul_one _

/-- Counterexample in dimension two showing that for the open square `R = (-1, 1)^2`, the point
`x₀ = (19 / 20, 19 / 20) ∈ R` near a corner, and radius `ρ = 1 / 2 ≤ inradius R`, the intersection
`R ∩ B(x₀, ρ)` has inradius strictly smaller than `ρ / 2`. -/
theorem corner_inradius_counterexample :
    let R : Opens (EuclideanSpace ℝ (Fin 2)) := Convex.orthotopeOpen (![1, 1] : Fin 2 → ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![19 / 20, 19 / 20] : Fin 2 → ℝ)
    let ρ : ℝ := 1 / 2
    x₀ ∈ (R : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ρ ≤ inradius R ∧
      inradius (R ⊓ Opens.mk (Metric.ball x₀ ρ) Metric.isOpen_ball) < ρ / 2 := by
  intro R x₀ ρ
  have ha : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hmono : Monotone (![1, 1] : Fin 2 → ℝ) := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num
  have hx₀R : x₀ ∈ (R : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, Convex.mem_orthotopeOpen_iff]
    intro i
    fin_cases i <;> simp [x₀] <;> norm_num
  have hinradR : inradius R = 1 := by
    simpa [R] using inradius_orthotopeOpen_eq_zero_idx ha hmono
  refine ⟨hx₀R, by rw [hinradR]; norm_num [ρ], ?_⟩
  let A : Opens (EuclideanSpace ℝ (Fin 2)) :=
    R ⊓ Opens.mk (Metric.ball x₀ ρ) Metric.isOpen_ball
  have hx₀A : x₀ ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨hx₀R, Metric.mem_ball_self (by norm_num [ρ])⟩
  have hbound : ∀ y ∈ (A : Set (EuclideanSpace ℝ (Fin 2))), boundaryDist A y ≤ 6 / 25 := by
    intro y hy
    have hyR : ∀ i : Fin 2, |y i| < (![1, 1] : Fin 2 → ℝ) i :=
      Convex.mem_orthotopeOpen_iff.mp hy.1
    have hy0_lt : y 0 < 1 := (abs_lt.mp (hyR 0)).2
    have hy1_lt : y 1 < 1 := (abs_lt.mp (hyR 1)).2
    have hyB : dist y x₀ < 1 / 2 := Metric.mem_ball.mp hy.2
    rw [boundaryDist_def]
    by_cases h0 : 1 - y 0 ≤ 6 / 25
    · let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, y 1]
      have hz_compl : z ∈ (A : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
        intro hzA
        have hz0 := (Convex.mem_orthotopeOpen_iff.mp hzA.1) 0
        simp [z] at hz0
      have hdist : dist y z ≤ 6 / 25 := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin 2, dist (y i) (z i) ^ 2 = (1 - y 0) ^ 2 := by
          rw [Fin.sum_univ_two]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.dist_eq]
          rw [sq_abs]
          ring
        rw [hsum, Real.sqrt_sq (by linarith)]
        exact h0
      exact (Metric.infDist_le_dist_of_mem hz_compl).trans hdist
    · by_cases h1 : 1 - y 1 ≤ 6 / 25
      · let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, 1]
        have hz_compl : z ∈ (A : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
          intro hzA
          have hz1 := (Convex.mem_orthotopeOpen_iff.mp hzA.1) 1
          simp [z] at hz1
        have hdist : dist y z ≤ 6 / 25 := by
          rw [EuclideanSpace.dist_eq]
          have hsum : ∑ i : Fin 2, dist (y i) (z i) ^ 2 = (1 - y 1) ^ 2 := by
            rw [Fin.sum_univ_two]
            simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.dist_eq]
            rw [sq_abs]
            ring
          rw [hsum, Real.sqrt_sq (by linarith)]
          exact h1
        exact (Metric.infDist_le_dist_of_mem hz_compl).trans hdist
      · push Not at h0 h1
        have hnorm_sq_gt : (13 / 50 : ℝ) ^ 2 < ‖y - x₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Fin.sum_univ_two]
          have hc0 : (y - x₀) 0 = y 0 - 19 / 20 := by simp [x₀]
          have hc1 : (y - x₀) 1 = y 1 - 19 / 20 := by simp [x₀]
          rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          nlinarith
        have hnorm_gt : (13 / 50 : ℝ) < ‖y - x₀‖ := by
          have := Real.sqrt_lt_sqrt (by norm_num) hnorm_sq_gt
          rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at this
        have hnorm_pos : 0 < ‖y - x₀‖ := by linarith
        have hnorm_lt : ‖y - x₀‖ < 1 / 2 := by rwa [← dist_eq_norm]
        let t : ℝ := (1 / 2) / ‖y - x₀‖
        let z : EuclideanSpace ℝ (Fin 2) := x₀ + t • (y - x₀)
        have hz_compl : z ∈ (A : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
          intro hzA
          have hzB : dist z x₀ < 1 / 2 := Metric.mem_ball.mp hzA.2
          have hdz : dist z x₀ = 1 / 2 := by
            rw [dist_eq_norm]
            have hsub : z - x₀ = t • (y - x₀) := by simp [z]
            rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
            dsimp only [t]
            field_simp [hnorm_pos.ne']
          linarith
        have hdist : dist y z ≤ 6 / 25 := by
          rw [dist_comm, dist_eq_norm]
          have hsub : z - y = (t - 1) • (y - x₀) := by
            dsimp only [z]
            rw [sub_smul, one_smul]
            abel
          have ht_gt : 1 < t := by
            dsimp only [t]
            rw [one_lt_div hnorm_pos]
            exact hnorm_lt
          rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
          have hval : (t - 1) * ‖y - x₀‖ = 1 / 2 - ‖y - x₀‖ := by
            dsimp only [t]
            field_simp [hnorm_pos.ne']
          linarith
        exact (Metric.infDist_le_dist_of_mem hz_compl).trans hdist
  have hinrad_le : inradius A ≤ 6 / 25 := by
    rw [inradius_def]
    refine csSup_le ⟨boundaryDist A x₀, x₀, hx₀A, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hbound y hy
  exact hinrad_le.trans_lt (by norm_num [ρ])

end CoveringAndCounterexamples

end

end Papers.arxiv_2604_11114
