module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unfair Star Parameters and Shifted-Entropy Potentials

Parameter identities, shifted-entropy Bregman divergence $D_\Phi(q \| p)$, and logarithmic
movement potentials $\Psi_{\mathrm{all}}, \Psi_{\mathrm{light}}, \Psi_{\mathrm{pot}}$ for
discrete-time unfair-star mirror descent (`UnfairStar.lean`), with exact constants
$C = 256, \kappa = 16, B_0 = 2, \tau = 8$.

## Main definitions

* `Papers.arxiv_2602_10337.IsSimplex`, `basisVec`, `l1Dist`: probability simplex, basis
  vertices, and $\ell_1$ distance on `Fin d → ℝ`.
* `Papers.arxiv_2602_10337.StarData`: parameters $(d, n, W)$ of an internal node of an HST.
* `Papers.arxiv_2602_10337.StarData.bregman`: shifted-entropy Bregman divergence $D_\Phi(q \| p)$.
* `Papers.arxiv_2602_10337.StarData.psiPot`, `StarData.psiPotShift`, `StarData.excessPot`:
  logarithmic movement and sub-step splitting potentials.

## Main results

* `Papers.arxiv_2602_10337.StarData.bregman_eVec_le`: $D_\Phi(e_k \| p) \le \frac{7}{16} R W$.
* `Papers.arxiv_2602_10337.StarData.psiPotShift_le`:
  $0 \le \Psi^{\mathrm{shift}}_{\mathrm{pot}}(p)$ and
  $\frac{100}{39} \Psi^{\mathrm{shift}}_{\mathrm{pot}}(p) \le \frac{1}{4} R W$.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2602_10337

/-- Probability simplex predicate on `Fin d → ℝ`. -/
structure IsSimplex {d : ℕ} (p : Fin d → ℝ) : Prop where
  /-- Every coordinate is nonnegative. -/
  nonneg : ∀ i : Fin d, 0 ≤ p i
  /-- Coordinates sum to `1`. -/
  sum_eq_one : (∑ i : Fin d, p i) = 1

theorem isSimplex_iff {d : ℕ} (p : Fin d → ℝ) :
    IsSimplex p ↔ (∀ i : Fin d, 0 ≤ p i) ∧ (∑ i : Fin d, p i) = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem isSimplex_le_one {d : ℕ} {p : Fin d → ℝ} (hp : IsSimplex p) (i : Fin d) :
    p i ≤ 1 := by
  have hle := Finset.single_le_sum (f := p) (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

/-- Standard basis vector `e_k : Fin d → ℝ`. -/
def basisVec {d : ℕ} (k : Fin d) : Fin d → ℝ :=
  fun i ↦ if i = k then 1 else 0

theorem basisVec_apply {d : ℕ} (k i : Fin d) :
    basisVec k i = if i = k then 1 else 0 := by rfl

theorem basisVec_isSimplex {d : ℕ} (k : Fin d) : IsSimplex (basisVec k) := by
  refine ⟨fun i ↦ by dsimp only [basisVec]; split_ifs <;> norm_num, ?_⟩
  simp [basisVec]

/-- $\ell_1$ distance $\|q - p\|_1 = \sum_i |q_i - p_i|$. -/
def l1Dist {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |q i - p i|

theorem l1Dist_eq_sum {d : ℕ} (p q : Fin d → ℝ) :
    l1Dist p q = ∑ i : Fin d, |q i - p i| := by rfl

theorem l1Dist_nonneg {d : ℕ} (p q : Fin d → ℝ) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem l1Dist_self {d : ℕ} (p : Fin d → ℝ) : l1Dist p p = 0 := by
  simp [l1Dist]

theorem l1Dist_triangle {d : ℕ} (p q r : Fin d → ℝ) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |r i - p i| = |(r i - q i) + (q i - p i)| := by ring_nf
    _ ≤ |r i - q i| + |q i - p i| := abs_add_le _ _
    _ = |q i - p i| + |r i - q i| := add_comm _ _

theorem l1Dist_le_two {d : ℕ} {p q : Fin d → ℝ} (hp : IsSimplex p) (hq : IsSimplex q) :
    l1Dist p q ≤ 2 := by
  unfold l1Dist
  calc ∑ i : Fin d, |q i - p i|
      ≤ ∑ i : Fin d, (q i + p i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := hp.1 i; have h2 := hq.1 i
        rw [abs_le]; constructor <;> linarith
    _ = (∑ i : Fin d, q i) + (∑ i : Fin d, p i) := Finset.sum_add_distrib
    _ = 2 := by rw [hq.2, hp.2]; norm_num

/-- Nonnegativity of the elementary KL divergence term $A \ln(A / B) - (A - B) \ge 0$. -/
theorem kl_term_nonneg {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 ≤ A * Real.log (A / B) - (A - B) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hB hA)
  have h2 : Real.log (B / A) = -Real.log (A / B) := by
    rw [Real.log_div hB.ne' hA.ne', Real.log_div hA.ne' hB.ne']; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hA.le
  have h4 : A * (B / A - 1) = B - A := by field_simp [hA.ne']
  linarith

/-- Unfair-star parameters associated with an internal node of an HST. -/
structure StarData (d : ℕ) where
  /-- Number of children is at least `2`. -/
  hd : 2 ≤ d
  /-- Leaf count of each child subtree. -/
  n : Fin d → ℕ
  /-- Every child subtree has at least one leaf. -/
  hn : ∀ i : Fin d, 1 ≤ n i
  /-- Edge weight at the internal node. -/
  W : ℝ
  /-- Edge weight is strictly positive. -/
  hW : 0 < W

namespace StarData

variable {d : ℕ} (S : StarData d)

/-- Total number of leaves $N = \sum_i n_i$. -/
def N : ℕ := ∑ i : Fin d, S.n i

theorem N_eq_sum : S.N = ∑ i : Fin d, S.n i := by rfl

theorem n_lt_N (i : Fin d) : S.n i < S.N := by
  have hd := S.hd
  have hex : ∃ j : Fin d, j ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  rcases hex with ⟨j, hji⟩
  have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ x ∈ ({i, j} : Finset (Fin d)), S.n x ≤ S.N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_pair hji.symm] at hle
  have hj := S.hn j
  omega

theorem two_le_N : 2 ≤ S.N := by
  have hd := S.hd
  have h0 : (0 : ℕ) < d := by omega
  have h1 := S.hn ⟨0, h0⟩
  have h2 := S.n_lt_N ⟨0, h0⟩
  omega

/-- Target competitive ratio $r_i = 256 (1 + \ln n_i)$ of child `i`. -/
noncomputable def r (i : Fin d) : ℝ :=
  256 * (1 + Real.log (S.n i : ℝ))

theorem r_eq (i : Fin d) : S.r i = 256 * (1 + Real.log (S.n i : ℝ)) := by rfl

/-- Target competitive ratio $R = 256 (1 + \ln N)$ of the parent node. -/
noncomputable def R : ℝ :=
  256 * (1 + Real.log (S.N : ℝ))

theorem R_eq : S.R = 256 * (1 + Real.log (S.N : ℝ)) := by rfl

/-- Amplification factor $\gamma_i = R / r_i$. -/
noncomputable def γ (i : Fin d) : ℝ :=
  S.R / S.r i

theorem γ_eq (i : Fin d) : S.γ i = S.R / S.r i := by rfl

/-- Mirror-descent weight $a_i = 16 R / (R - r_i)$. -/
noncomputable def a (i : Fin d) : ℝ :=
  16 * S.R / (S.R - S.r i)

/-- Shift parameter $\delta_i$ separating the (at most one) heavy child $2 n_i > N$ from light
children $2 n_i \le N$. -/
noncomputable def δ (i : Fin d) : ℝ :=
  if S.N < 2 * S.n i then
    (S.n i : ℝ) / ((S.N : ℝ) - (S.n i : ℝ))
  else
    (S.n i : ℝ) / ((S.N : ℝ) * Real.log ((S.N : ℝ) / (S.n i : ℝ)))

theorem r_ge_256 (i : Fin d) : 256 ≤ S.r i := by
  have h1 : (1 : ℝ) ≤ (S.n i : ℝ) := by exact_mod_cast S.hn i
  have hlog : 0 ≤ Real.log (S.n i : ℝ) := Real.log_nonneg h1
  unfold r; linarith

theorem r_pos (i : Fin d) : 0 < S.r i := lt_of_lt_of_le (by norm_num) (S.r_ge_256 i)

theorem R_ge_256 : 256 ≤ S.R := by
  have h1 : (1 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 1 ≤ S.N)
  have hlog : 0 ≤ Real.log (S.N : ℝ) := Real.log_nonneg h1
  unfold R; linarith

theorem R_pos : 0 < S.R := lt_of_lt_of_le (by norm_num) S.R_ge_256

theorem log_N_div_n_pos (i : Fin d) : 0 < Real.log ((S.N : ℝ) / (S.n i : ℝ)) := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hlt : (S.n i : ℝ) < (S.N : ℝ) := by exact_mod_cast S.n_lt_N i
  exact Real.log_pos ((one_lt_div hni).mpr hlt)

theorem R_sub_r_eq (i : Fin d) :
    S.R - S.r i = 256 * Real.log ((S.N : ℝ) / (S.n i : ℝ)) := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  unfold R r
  rw [Real.log_div hN.ne' hni.ne']
  ring

theorem R_sub_r_pos (i : Fin d) : 0 < S.R - S.r i := by
  rw [S.R_sub_r_eq i]
  exact mul_pos (by norm_num) (S.log_N_div_n_pos i)

theorem γ_pos (i : Fin d) : 0 < S.γ i := div_pos S.R_pos (S.r_pos i)

theorem a_pos (i : Fin d) : 0 < S.a i :=
  div_pos (mul_pos (by norm_num) S.R_pos) (S.R_sub_r_pos i)

theorem δ_pos (i : Fin d) : 0 < S.δ i := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have hlt : (S.n i : ℝ) < (S.N : ℝ) := by exact_mod_cast S.n_lt_N i
  have hlog := S.log_N_div_n_pos i
  unfold δ
  split_ifs
  · exact div_pos hni (by linarith)
  · exact div_pos hni (mul_pos hN hlog)

theorem γ_div_a (i : Fin d) : S.γ i / S.a i = (S.R - S.r i) / (16 * S.r i) := by
  unfold γ a
  have hR : S.R ≠ 0 := S.R_pos.ne'
  have hr : S.r i ≠ 0 := (S.r_pos i).ne'
  have hsub : S.R - S.r i ≠ 0 := (S.R_sub_r_pos i).ne'
  field_simp

theorem heavy_unique {i j : Fin d} (hi : S.N < 2 * S.n i) (hj : S.N < 2 * S.n j) : i = j := by
  by_contra hne
  have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ x ∈ ({i, j} : Finset (Fin d)), S.n x ≤ S.N :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_pair hne] at hle
  omega

/-! ### Four Exact Parameter Identities -/

private lemma heavy_one_add_inv_δ {i : Fin d} (hi : S.N < 2 * S.n i) :
    1 + (S.δ i)⁻¹ = (S.N : ℝ) / (S.n i : ℝ) := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hlt : (S.n i : ℝ) < (S.N : ℝ) := by exact_mod_cast S.n_lt_N i
  unfold δ
  simp only [hi, ↓reduceIte]
  field_simp [hni.ne', (sub_pos.mpr hlt).ne']
  ring

private lemma heavy_δ_mul_log_le_one {i : Fin d} (hi : S.N < 2 * S.n i) :
    S.δ i * Real.log (1 + (S.δ i)⁻¹) ≤ 1 := by
  rw [S.heavy_one_add_inv_δ hi]
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hlt : (S.n i : ℝ) < (S.N : ℝ) := by exact_mod_cast S.n_lt_N i
  have hx : 0 < (S.N : ℝ) / (S.n i : ℝ) := div_pos (by linarith) hni
  have hlog := Real.log_le_sub_one_of_pos hx
  unfold δ
  simp only [hi, ↓reduceIte]
  have hsub : (S.N : ℝ) / (S.n i : ℝ) - 1 = ((S.N : ℝ) - (S.n i : ℝ)) / (S.n i : ℝ) := by
    field_simp [hni.ne']
  rw [hsub] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hni (sub_pos.mpr hlt)).le
  have h1 : (S.n i : ℝ) / ((S.N : ℝ) - (S.n i : ℝ)) *
      (((S.N : ℝ) - (S.n i : ℝ)) / (S.n i : ℝ)) = 1 := by
    field_simp [hni.ne', (sub_pos.mpr hlt).ne']
  linarith

private lemma heavy_a_div_δ_le {i : Fin d} (hi : S.N < 2 * S.n i) :
    S.a i / S.δ i ≤ S.R / 8 := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have hlt : (S.n i : ℝ) < (S.N : ℝ) := by exact_mod_cast S.n_lt_N i
  have h2 : (S.N : ℝ) < 2 * (S.n i : ℝ) := by exact_mod_cast hi
  have hx : 0 < (S.N : ℝ) / (S.n i : ℝ) := div_pos hN hni
  have hlog_lb := Real.one_sub_inv_le_log_of_pos hx
  have hlog_pos := S.log_N_div_n_pos i
  have h1 : 1 - ((S.N : ℝ) / (S.n i : ℝ))⁻¹ = ((S.N : ℝ) - (S.n i : ℝ)) / (S.N : ℝ) := by
    field_simp [hN.ne', hni.ne']
  rw [h1] at hlog_lb
  have hratio : ((S.N : ℝ) - (S.n i : ℝ)) / (S.n i : ℝ) ≤
      2 * Real.log ((S.N : ℝ) / (S.n i : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_lb (by norm_num : (0 : ℝ) ≤ 2)
    have hstep : ((S.N : ℝ) - (S.n i : ℝ)) / (S.n i : ℝ) ≤
        2 * (((S.N : ℝ) - (S.n i : ℝ)) / (S.N : ℝ)) := by
      rw [div_le_iff₀ hni]
      have : 2 * (((S.N : ℝ) - (S.n i : ℝ)) / (S.N : ℝ)) * (S.n i : ℝ) =
          ((S.N : ℝ) - (S.n i : ℝ)) * (2 * (S.n i : ℝ) / (S.N : ℝ)) := by ring
      rw [this]
      have hge1 : 1 ≤ 2 * (S.n i : ℝ) / (S.N : ℝ) := (one_le_div hN).mpr h2.le
      nlinarith
    linarith
  unfold a δ
  simp only [hi, ↓reduceIte, S.R_sub_r_eq i]
  have hsimp : 16 * S.R / (256 * Real.log ((S.N : ℝ) / (S.n i : ℝ))) /
      ((S.n i : ℝ) / ((S.N : ℝ) - (S.n i : ℝ))) =
      (S.R / 16) * (((S.N : ℝ) - (S.n i : ℝ)) / (S.n i : ℝ)) /
        Real.log ((S.N : ℝ) / (S.n i : ℝ)) := by
    field_simp [hni.ne', (sub_pos.mpr hlt).ne', hlog_pos.ne']; ring
  rw [hsimp, div_le_iff₀ hlog_pos]
  have hR := S.R_pos
  nlinarith

private lemma light_log_one_add_inv_δ_le {i : Fin d} (hi : ¬S.N < 2 * S.n i) :
    Real.log (1 + (S.δ i)⁻¹) ≤ 3 * Real.log ((S.N : ℝ) / (S.n i : ℝ)) := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have h2 : 2 * (S.n i : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hi)
  set x : ℝ := (S.N : ℝ) / (S.n i : ℝ)
  have hx2 : 2 ≤ x := (le_div_iff₀ hni).mpr (by linarith)
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := S.log_N_div_n_pos i
  have hδeq : 1 + (S.δ i)⁻¹ = 1 + x * Real.log x := by
    unfold δ
    simp only [hi, ↓reduceIte]
    dsimp only [x]
    field_simp [hni.ne', hN.ne', hlogx.ne']
  rw [hδeq]
  have hlog_ub : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
  have hx_mul : x * Real.log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog_ub hxpos.le
  have hsq : 4 ≤ x ^ 2 := by nlinarith
  have hpoly : 1 + x * Real.log x ≤ x ^ 3 := by nlinarith
  have hpos_lhs : 0 < 1 + x * Real.log x := by positivity
  calc Real.log (1 + x * Real.log x)
      ≤ Real.log (x ^ 3) := Real.log_le_log hpos_lhs hpoly
    _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num

private lemma light_a_le {i : Fin d} (hi : ¬S.N < 2 * S.n i) : S.a i ≤ S.R / 8 := by
  have hni : (0 : ℝ) < (S.n i : ℝ) := by exact_mod_cast (by have := S.hn i; omega : 0 < S.n i)
  have h2 : 2 * (S.n i : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hi)
  have hx2 : (2 : ℝ) ≤ (S.N : ℝ) / (S.n i : ℝ) := (le_div_iff₀ hni).mpr (by linarith)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogx : (1 : ℝ) / 2 ≤ Real.log ((S.N : ℝ) / (S.n i : ℝ)) :=
    le_trans hlog2 (Real.log_le_log (by norm_num) hx2)
  unfold a
  rw [S.R_sub_r_eq i, div_le_iff₀ (mul_pos (by norm_num) (S.log_N_div_n_pos i))]
  have hR := S.R_pos
  nlinarith

private lemma light_a_mul_log_le {i : Fin d} (hi : ¬S.N < 2 * S.n i) :
    S.a i * Real.log (1 + (S.δ i)⁻¹) ≤ (3 : ℝ) / 16 * S.R := by
  have h1 := S.light_log_one_add_inv_δ_le hi
  have hmul := mul_le_mul_of_nonneg_left h1 (S.a_pos i).le
  have hlog_pos := S.log_N_div_n_pos i
  have heq : S.a i * (3 * Real.log ((S.N : ℝ) / (S.n i : ℝ))) = (3 : ℝ) / 16 * S.R := by
    unfold a
    rw [S.R_sub_r_eq i]
    field_simp [hlog_pos.ne']
    ring
  linarith

private lemma light_δ_mul_log_le {i : Fin d} (hi : ¬S.N < 2 * S.n i) :
    S.δ i * Real.log (1 + (S.δ i)⁻¹) ≤ 3 * (S.n i : ℝ) / (S.N : ℝ) := by
  have h1 := S.light_log_one_add_inv_δ_le hi
  have hmul := mul_le_mul_of_nonneg_left h1 (S.δ_pos i).le
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have hlog_pos := S.log_N_div_n_pos i
  have heq : S.δ i * (3 * Real.log ((S.N : ℝ) / (S.n i : ℝ))) =
      3 * (S.n i : ℝ) / (S.N : ℝ) := by
    unfold δ
    simp only [hi, ↓reduceIte]
    field_simp [hN.ne', hlog_pos.ne']
  linarith

private lemma light_δ_div_a {i : Fin d} (hi : ¬S.N < 2 * S.n i) :
    S.δ i / S.a i = (16 / S.R) * ((S.n i : ℝ) / (S.N : ℝ)) := by
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have hR : S.R ≠ 0 := S.R_pos.ne'
  have hlog_pos := S.log_N_div_n_pos i
  unfold δ a
  simp only [hi, ↓reduceIte, S.R_sub_r_eq i]
  field_simp [hN.ne', hR, hlog_pos.ne']
  ring

theorem sum_light_δ_div_a_le_of_heavy {iStar : Fin d} (hstar : S.N < 2 * S.n iStar)
    {p : Fin d → ℝ} (hp : IsSimplex p) :
    (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) ≤
      ∑ i : Fin d, p i / S.a i := by
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
  have hniStar : (0 : ℝ) < (S.n iStar : ℝ) := by
    exact_mod_cast (by have := S.hn iStar; omega : 0 < S.n iStar)
  have hR := S.R_pos
  have hinv_min : ∀ j : Fin d, (S.a iStar)⁻¹ ≤ (S.a j)⁻¹ := by
    intro j
    have hnj_le : S.n j ≤ S.n iStar := by
      by_cases hjeq : j = iStar
      · subst hjeq; exact le_rfl
      · have hnot : ¬S.N < 2 * S.n j := fun hj ↦ hjeq (S.heavy_unique hj hstar)
        omega
    have hnj_pos : (0 : ℝ) < (S.n j : ℝ) := by
      exact_mod_cast (by have := S.hn j; omega : 0 < S.n j)
    have hdiv_le : (S.N : ℝ) / (S.n iStar : ℝ) ≤ (S.N : ℝ) / (S.n j : ℝ) :=
      div_le_div_of_nonneg_left hN.le hnj_pos (by exact_mod_cast hnj_le)
    have hlog_le : Real.log ((S.N : ℝ) / (S.n iStar : ℝ)) ≤
        Real.log ((S.N : ℝ) / (S.n j : ℝ)) :=
      Real.log_le_log (div_pos hN hniStar) hdiv_le
    unfold a
    rw [S.R_sub_r_eq iStar, S.R_sub_r_eq j]
    have h1 : (16 * S.R / (256 * Real.log ((S.N : ℝ) / (S.n iStar : ℝ))))⁻¹ =
        (16 / S.R) * Real.log ((S.N : ℝ) / (S.n iStar : ℝ)) := by
      field_simp [hR.ne', (S.log_N_div_n_pos iStar).ne']; ring
    have h2 : (16 * S.R / (256 * Real.log ((S.N : ℝ) / (S.n j : ℝ))))⁻¹ =
        (16 / S.R) * Real.log ((S.N : ℝ) / (S.n j : ℝ)) := by
      field_simp [hR.ne', (S.log_N_div_n_pos j).ne']; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hrhs : (S.a iStar)⁻¹ ≤ ∑ i : Fin d, p i / S.a i := by
    calc (S.a iStar)⁻¹ = ∑ i : Fin d, p i * (S.a iStar)⁻¹ := by
          rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ ∑ i : Fin d, p i * (S.a i)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinv_min i) (hp.1 i)
      _ = ∑ i : Fin d, p i / S.a i := Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv ..).symm
  have hsum_n : (∑ i : Fin d, if S.N < 2 * S.n i then (0 : ℝ) else (S.n i : ℝ)) =
      (S.N : ℝ) - (S.n iStar : ℝ) := by
    have hsplit : (∑ i : Fin d, (S.n i : ℝ)) = (S.N : ℝ) := by
      unfold N; exact_mod_cast rfl
    have h2 : (∑ i : Fin d, (S.n i : ℝ)) =
        (S.n iStar : ℝ) + ∑ i : Fin d, if S.N < 2 * S.n i then (0 : ℝ) else (S.n i : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
      simp only [hstar, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ iStar := (Finset.mem_erase.mp hj).1
      have hnot : ¬S.N < 2 * S.n j := fun h ↦ hne (S.heavy_unique h hstar)
      simp only [hnot, ↓reduceIte]
    linarith
  have hlhs : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) =
      (16 / S.R) * (1 - (S.n iStar : ℝ) / (S.N : ℝ)) := by
    have hcongr : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) =
        ∑ i : Fin d, (16 / S.R) * ((if S.N < 2 * S.n i then (0 : ℝ) else (S.n i : ℝ)) /
          (S.N : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · simp
      · exact S.light_δ_div_a h
    rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div, hsum_n]
    field_simp [hN.ne', hR.ne']
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hN hniStar)
  have hinv_eq : ((S.N : ℝ) / (S.n iStar : ℝ))⁻¹ = (S.n iStar : ℝ) / (S.N : ℝ) := by
    field_simp [hN.ne', hniStar.ne']
  rw [hinv_eq] at hlog
  have haStar : (S.a iStar)⁻¹ = (16 / S.R) * Real.log ((S.N : ℝ) / (S.n iStar : ℝ)) := by
    unfold a; rw [S.R_sub_r_eq iStar]
    field_simp [hR.ne', (S.log_N_div_n_pos iStar).ne']; ring
  have hstep : (16 / S.R) * (1 - (S.n iStar : ℝ) / (S.N : ℝ)) ≤ (S.a iStar)⁻¹ := by
    rw [haStar]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

theorem sum_light_δ_div_a_le {p : Fin d → ℝ} (hp : IsSimplex p) :
    (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) ≤
      2 * ∑ i : Fin d, p i / S.a i := by
  by_cases hex : ∃ iStar : Fin d, S.N < 2 * S.n iStar
  · rcases hex with ⟨iStar, hstar⟩
    have h1 := S.sum_light_δ_div_a_le_of_heavy hstar hp
    have hnn : 0 ≤ ∑ i : Fin d, p i / S.a i :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (hp.1 i) (S.a_pos i).le
    linarith
  · push Not at hex
    have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
    have hR := S.R_pos
    have hlhs : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) = 16 / S.R := by
      have hc : (∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.δ i / S.a i) =
          ∑ i : Fin d, (16 / S.R) * ((S.n i : ℝ) / (S.N : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : ¬S.N < 2 * S.n i := not_lt.mpr (hex i)
        simp only [hi, ↓reduceIte]
        exact S.light_δ_div_a hi
      rw [hc, ← Finset.mul_sum, ← Finset.sum_div]
      have hsumN : (∑ i : Fin d, (S.n i : ℝ)) = (S.N : ℝ) := by unfold N; exact_mod_cast rfl
      rw [hsumN, div_self hN.ne', mul_one]
    have hinv_ge : ∀ i : Fin d, 8 / S.R ≤ (S.a i)⁻¹ := by
      intro i
      have ha := S.light_a_le (not_lt.mpr (hex i))
      have h1 : (S.R / 8)⁻¹ ≤ (S.a i)⁻¹ := inv_anti₀ (S.a_pos i) ha
      have h2 : (S.R / 8)⁻¹ = 8 / S.R := by field_simp [hR.ne']
      linarith
    have hrhs : 8 / S.R ≤ ∑ i : Fin d, p i / S.a i := by
      calc 8 / S.R = ∑ i : Fin d, p i * (8 / S.R) := by rw [← Finset.sum_mul, hp.2, one_mul]
        _ ≤ ∑ i : Fin d, p i * (S.a i)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinv_ge i) (hp.1 i)
        _ = ∑ i : Fin d, p i / S.a i := Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv ..).symm
    have h2eq : 2 * (8 / S.R) = 16 / S.R := by ring
    linarith

/-! ### Shifted-Entropy Bregman Divergence and Movement Potentials -/

/-- Shifted-entropy Bregman divergence $D_\Phi(q \| p)$. -/
noncomputable def bregman (p q : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d,
    S.W * S.a i * ((q i + S.δ i) * Real.log ((q i + S.δ i) / (p i + S.δ i)) - (q i - p i))

theorem bregman_eq_sum (p q : Fin d → ℝ) :
    S.bregman p q = ∑ i : Fin d,
      S.W * S.a i *
        ((q i + S.δ i) * Real.log ((q i + S.δ i) / (p i + S.δ i)) - (q i - p i)) := by rfl

/-- All-children logarithmic potential $\Psi_{\mathrm{all}}(p) =
\sum_i W \delta_i \ln(p_i + \delta_i)$. -/
noncomputable def psiAll (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, S.W * S.δ i * Real.log (p i + S.δ i)

theorem psiAll_eq_sum (p : Fin d → ℝ) :
    S.psiAll p = ∑ i : Fin d, S.W * S.δ i * Real.log (p i + S.δ i) := by rfl

/-- Light-children logarithmic potential $\Psi_{\mathrm{light}}(p)$. -/
noncomputable def psiLight (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p i + S.δ i)

theorem psiLight_eq_sum (p : Fin d → ℝ) :
    S.psiLight p =
      ∑ i : Fin d, if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p i + S.δ i) := by rfl

/-- Combined movement potential $\Psi_{\mathrm{pot}}(p) = 5 \Psi_{\mathrm{all}}(p) +
\Psi_{\mathrm{light}}(p)$. -/
noncomputable def psiPot (p : Fin d → ℝ) : ℝ :=
  5 * S.psiAll p + S.psiLight p

theorem psiPot_eq (p : Fin d → ℝ) : S.psiPot p = 5 * S.psiAll p + S.psiLight p := by rfl

/-- Nonnegative shifted movement potential $\Psi_{\mathrm{pot}}(p) - \Psi_{\mathrm{pot}}(0)$. -/
noncomputable def psiPotShift (p : Fin d → ℝ) : ℝ :=
  S.psiPot p - S.psiPot (fun _ ↦ 0)

theorem psiPotShift_sub (p₁ p₂ : Fin d → ℝ) :
    S.psiPotShift p₂ - S.psiPotShift p₁ = S.psiPot p₂ - S.psiPot p₁ := by
  unfold psiPotShift; ring

theorem psiPotShift_nonneg {p : Fin d → ℝ} (hp : ∀ i : Fin d, 0 ≤ p i) :
    0 ≤ S.psiPotShift p := by
  have hall : S.psiAll (fun _ ↦ 0) ≤ S.psiAll p := by
    unfold psiAll
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hδ := S.δ_pos i
    have hlog := Real.log_le_log (by linarith) (by linarith [hp i] : 0 + S.δ i ≤ p i + S.δ i)
    exact mul_le_mul_of_nonneg_left hlog (mul_pos S.hW hδ).le
  have hlight : S.psiLight (fun _ ↦ 0) ≤ S.psiLight p := by
    unfold psiLight
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : S.N < 2 * S.n i
    · simp only [hi, ↓reduceIte, le_rfl]
    · simp only [hi, ↓reduceIte]
      have hδ := S.δ_pos i
      have hlog := Real.log_le_log (by linarith) (by linarith [hp i] : 0 + S.δ i ≤ p i + S.δ i)
      exact mul_le_mul_of_nonneg_left hlog (mul_pos S.hW hδ).le
  unfold psiPotShift psiPot; linarith

/-- Stored excess movement potential $E(p_{\mathrm{obs}}, p_{\mathrm{int}}) =
W \|p_{\mathrm{int}} - p_{\mathrm{obs}}\|_1$. -/
def excessPot (p_obs p_int : Fin d → ℝ) : ℝ :=
  S.W * l1Dist p_obs p_int

theorem excessPot_eq (p_obs p_int : Fin d → ℝ) :
    S.excessPot p_obs p_int = S.W * l1Dist p_obs p_int := by rfl

theorem excessPot_nonneg (p_obs p_int : Fin d → ℝ) : 0 ≤ S.excessPot p_obs p_int :=
  mul_nonneg S.hW.le (l1Dist_nonneg p_obs p_int)

@[simp]
theorem excessPot_self (p : Fin d → ℝ) : S.excessPot p p = 0 := by
  simp [excessPot]

theorem excessPot_le {p_obs p_int : Fin d → ℝ} (ho : IsSimplex p_obs) (hi : IsSimplex p_int) :
    S.excessPot p_obs p_int ≤ (1 : ℝ) / 128 * S.R * S.W := by
  unfold excessPot
  have hl1 := l1Dist_le_two ho hi
  have hR := S.R_ge_256
  have hW := S.hW
  nlinarith

theorem bregman_nonneg {p q : Fin d → ℝ} (hp : IsSimplex p) (hq : IsSimplex q) :
    0 ≤ S.bregman p q := by
  unfold bregman
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hA : 0 < q i + S.δ i := add_pos_of_nonneg_of_pos (hq.1 i) (S.δ_pos i)
  have hB : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
  have hkl := kl_term_nonneg hA hB
  have hsub : (q i + S.δ i) - (p i + S.δ i) = q i - p i := by ring
  rw [hsub] at hkl
  exact mul_nonneg (mul_pos S.hW (S.a_pos i)).le hkl

theorem bregman_three_point {p p' q : Fin d → ℝ}
    (hp : IsSimplex p) (hp' : IsSimplex p') (hq : IsSimplex q) :
    S.bregman p q - S.bregman p' q - S.bregman p p' =
      ∑ i : Fin d, S.W * S.a i * (q i - p' i) * Real.log ((p' i + S.δ i) / (p i + S.δ i)) := by
  unfold bregman
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hP : 0 < p i + S.δ i := add_pos_of_nonneg_of_pos (hp.1 i) (S.δ_pos i)
  have hP' : 0 < p' i + S.δ i := add_pos_of_nonneg_of_pos (hp'.1 i) (S.δ_pos i)
  have hQ : 0 < q i + S.δ i := add_pos_of_nonneg_of_pos (hq.1 i) (S.δ_pos i)
  rw [Real.log_div hQ.ne' hP.ne', Real.log_div hQ.ne' hP'.ne', Real.log_div hP'.ne' hP.ne']
  ring

/-- Uniform upper bound $D_\Phi(e_k \| p) \le \frac{7}{16} R W$ on the Bregman divergence to any
vertex $e_k$ of the simplex. -/
theorem bregman_eVec_le {p : Fin d → ℝ} (hp : IsSimplex p) (k : Fin d) :
    S.bregman p (basisVec k) ≤ (7 : ℝ) / 16 * S.R * S.W := by
  have hcoord : ∀ i : Fin d,
      S.W * S.a i * ((basisVec k i + S.δ i) *
        Real.log ((basisVec k i + S.δ i) / (p i + S.δ i)) - (basisVec k i - p i)) ≤
      (if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W
       else (if i = k then (3 : ℝ) / 16 * S.R * S.W else 0) + (1 : ℝ) / 8 * S.R * S.W * p i) := by
    intro i
    have hδ := S.δ_pos i
    have ha := S.a_pos i
    have hW := S.hW
    have hpi0 := hp.1 i
    have hpi1 := isSimplex_le_one hp i
    have hB : 0 < p i + S.δ i := by linarith
    by_cases hheavy : S.N < 2 * S.n i
    · simp only [hheavy, ↓reduceIte]
      have hA : 0 < basisVec k i + S.δ i := by
        dsimp only [basisVec]; split_ifs <;> linarith
      have hkl_ub : (basisVec k i + S.δ i) *
          Real.log ((basisVec k i + S.δ i) / (p i + S.δ i)) - (basisVec k i - p i) ≤
          (S.δ i)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hA hB)
        have hmul := mul_le_mul_of_nonneg_left h1 hA.le
        have h2 : (basisVec k i + S.δ i) * ((basisVec k i + S.δ i) / (p i + S.δ i) - 1) -
            (basisVec k i - p i) = (basisVec k i - p i) ^ 2 / (p i + S.δ i) := by
          field_simp [hB.ne']; ring
        have hsq : (basisVec k i - p i) ^ 2 ≤ 1 := by
          dsimp only [basisVec]; split_ifs <;> nlinarith
        have hdiv : (basisVec k i - p i) ^ 2 / (p i + S.δ i) ≤ 1 / S.δ i :=
          (div_le_div_of_nonneg_right hsq hB.le).trans
            (div_le_div_of_nonneg_left (by norm_num) hδ (by linarith))
        rw [one_div] at hdiv
        linarith
      have hmul := mul_le_mul_of_nonneg_left hkl_ub (mul_pos hW ha).le
      have hheavy_bd := S.heavy_a_div_δ_le hheavy
      have heq : S.W * S.a i * (S.δ i)⁻¹ = S.W * (S.a i / S.δ i) := by ring
      nlinarith
    · simp only [hheavy, ↓reduceIte]
      have ha_le := S.light_a_le hheavy
      by_cases hik : i = k
      · subst hik
        simp only [basisVec, ↓reduceIte]
        have hlog_le : Real.log ((1 + S.δ i) / (p i + S.δ i)) ≤ Real.log (1 + (S.δ i)⁻¹) := by
          apply Real.log_le_log (div_pos (by linarith) hB)
          have h1 : (1 + S.δ i) / (p i + S.δ i) ≤ (1 + S.δ i) / S.δ i :=
            div_le_div_of_nonneg_left (by linarith) hδ (by linarith)
          have h2 : (1 + S.δ i) / S.δ i = 1 + (S.δ i)⁻¹ := by field_simp [hδ.ne']; ring
          linarith
        have hδlog : S.δ i * Real.log (1 + (S.δ i)⁻¹) ≤ 1 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (S.δ i)⁻¹)
          have hmul := mul_le_mul_of_nonneg_left h1 hδ.le
          have h2 : S.δ i * (1 + (S.δ i)⁻¹ - 1) = 1 := by field_simp [hδ.ne']; ring
          linarith
        have hterm : (1 + S.δ i) * Real.log ((1 + S.δ i) / (p i + S.δ i)) - (1 - p i) ≤
            Real.log (1 + (S.δ i)⁻¹) + p i := by
          have h1 := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ 1 + S.δ i)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hterm (mul_pos hW ha).le
        have h316 := mul_le_mul_of_nonneg_left (S.light_a_mul_log_le hheavy) hW.le
        have hap : S.W * S.a i * p i ≤ S.W * (S.R / 8) * p i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hW.le) hpi0
        linarith
      · simp only [basisVec, hik, ↓reduceIte, zero_add, zero_sub]
        have hlog_le : Real.log (S.δ i / (p i + S.δ i)) ≤ 0 :=
          Real.log_nonpos (div_pos hδ hB).le ((div_le_one hB).mpr (by linarith))
        have hterm : S.δ i * Real.log (S.δ i / (p i + S.δ i)) - -p i ≤ p i := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hterm (mul_pos hW ha).le
        have hap : S.W * S.a i * p i ≤ S.W * (S.R / 8) * p i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hW.le) hpi0
        linarith
  have hsum_heavy : (∑ i : Fin d, if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W else 0) ≤
      (1 : ℝ) / 8 * S.R * S.W := by
    by_cases hex : ∃ iStar : Fin d, S.N < 2 * S.n iStar
    · rcases hex with ⟨iStar, hstar⟩
      rw [Finset.sum_eq_single iStar]
      · simp only [hstar, ↓reduceIte, le_rfl]
      · intro j _ hjne
        have hnot : ¬S.N < 2 * S.n j := fun h ↦ hjne (S.heavy_unique h hstar)
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ iStar) h
    · push Not at hex
      have hzero : (∑ i : Fin d, if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp only [not_lt.mpr (hex i), ↓reduceIte]
      rw [hzero]; have := S.R_pos; have := S.hW; positivity
  have hsum_k : (∑ i : Fin d, if i = k then (3 : ℝ) / 16 * S.R * S.W else 0) =
      (3 : ℝ) / 16 * S.R * S.W := by simp
  have hsum_p : (∑ i : Fin d, (1 : ℝ) / 8 * S.R * S.W * p i) = (1 : ℝ) / 8 * S.R * S.W := by
    rw [← Finset.mul_sum, hp.2, mul_one]
  calc S.bregman p (basisVec k)
      ≤ ∑ i : Fin d,
          (if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W
           else (if i = k then (3 : ℝ) / 16 * S.R * S.W else 0) +
             (1 : ℝ) / 8 * S.R * S.W * p i) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ ≤ ∑ i : Fin d,
          ((if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W else 0) +
           (if i = k then (3 : ℝ) / 16 * S.R * S.W else 0) +
           (1 : ℝ) / 8 * S.R * S.W * p i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hRW : 0 ≤ S.R * S.W := mul_nonneg S.R_pos.le S.hW.le
        have hpi := hp.1 i
        split_ifs <;> nlinarith
    _ = (∑ i : Fin d, if S.N < 2 * S.n i then (1 : ℝ) / 8 * S.R * S.W else 0) +
          (∑ i : Fin d, if i = k then (3 : ℝ) / 16 * S.R * S.W else 0) +
          (∑ i : Fin d, (1 : ℝ) / 8 * S.R * S.W * p i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (7 : ℝ) / 16 * S.R * S.W := by rw [hsum_k, hsum_p]; linarith

/-- Uniform variation bound on the movement potential $\frac{100}{39} \Psi_{\mathrm{pot}}$ across
any nonnegative `p₁` and simplex point `p₂`. -/
theorem psiPot_diff_le {p₁ p₂ : Fin d → ℝ} (hp₁ : ∀ i : Fin d, 0 ≤ p₁ i) (hp₂ : IsSimplex p₂) :
    (100 : ℝ) / 39 * (S.psiPot p₂ - S.psiPot p₁) ≤ (1 : ℝ) / 4 * S.R * S.W := by
  have hlog_bound : ∀ i : Fin d,
      Real.log (p₂ i + S.δ i) - Real.log (p₁ i + S.δ i) ≤ Real.log (1 + (S.δ i)⁻¹) := by
    intro i
    have hδ := S.δ_pos i
    have h1 : 0 < p₁ i + S.δ i := add_pos_of_nonneg_of_pos (hp₁ i) hδ
    have h2 : 0 < p₂ i + S.δ i := add_pos_of_nonneg_of_pos (hp₂.1 i) hδ
    rw [← Real.log_div h2.ne' h1.ne']
    apply Real.log_le_log (div_pos h2 h1)
    have hp2_le : p₂ i ≤ 1 := isSimplex_le_one hp₂ i
    have hstep1 : (p₂ i + S.δ i) / (p₁ i + S.δ i) ≤ (1 + S.δ i) / S.δ i :=
      (div_le_div_of_nonneg_right (by linarith) h1.le).trans
        (div_le_div_of_nonneg_left (by linarith) hδ (by linarith [hp₁ i]))
    have hstep2 : (1 + S.δ i) / S.δ i = 1 + (S.δ i)⁻¹ := by field_simp [hδ.ne']; ring
    linarith
  have hlight_var : S.psiLight p₂ - S.psiLight p₁ ≤ 3 * S.W := by
    unfold psiLight
    rw [← Finset.sum_sub_distrib]
    have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.two_le_N; omega : 0 < S.N)
    calc ∑ i : Fin d,
          ((if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p₂ i + S.δ i)) -
           (if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p₁ i + S.δ i)))
        ≤ ∑ i : Fin d, 3 * S.W * ((S.n i : ℝ) / (S.N : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : S.N < 2 * S.n i
          · simp only [hi, ↓reduceIte, sub_self]
            have := S.hW; positivity
          · simp only [hi, ↓reduceIte]
            have h1 := mul_le_mul_of_nonneg_left (hlog_bound i)
              (mul_pos S.hW (S.δ_pos i)).le
            have h2 := mul_le_mul_of_nonneg_left (S.light_δ_mul_log_le hi) S.hW.le
            have halg : S.W * (3 * (S.n i : ℝ) / (S.N : ℝ)) =
                3 * S.W * ((S.n i : ℝ) / (S.N : ℝ)) := by ring
            linarith
      _ = 3 * S.W * ((∑ i : Fin d, (S.n i : ℝ)) / (S.N : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = 3 * S.W := by
          have hsumN : (∑ i : Fin d, (S.n i : ℝ)) = (S.N : ℝ) := by unfold N; exact_mod_cast rfl
          rw [hsumN, div_self hN.ne', mul_one]
  have hall_var : S.psiAll p₂ - S.psiAll p₁ ≤ 4 * S.W := by
    have hdiff : (S.psiAll p₂ - S.psiAll p₁) - (S.psiLight p₂ - S.psiLight p₁) ≤ S.W := by
      unfold psiAll psiLight
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hsimp : ∀ i : Fin d,
          (S.W * S.δ i * Real.log (p₂ i + S.δ i) - S.W * S.δ i * Real.log (p₁ i + S.δ i)) -
            ((if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p₂ i + S.δ i)) -
             (if S.N < 2 * S.n i then 0 else S.W * S.δ i * Real.log (p₁ i + S.δ i))) =
          if S.N < 2 * S.n i then
            S.W * S.δ i * (Real.log (p₂ i + S.δ i) - Real.log (p₁ i + S.δ i))
          else 0 := fun i ↦ by split_ifs <;> ring
      simp_rw [hsimp]
      by_cases hex : ∃ iStar : Fin d, S.N < 2 * S.n iStar
      · rcases hex with ⟨iStar, hstar⟩
        rw [Finset.sum_eq_single iStar]
        · simp only [hstar, ↓reduceIte]
          have h1 := mul_le_mul_of_nonneg_left (hlog_bound iStar)
            (mul_pos S.hW (S.δ_pos iStar)).le
          have h2 := mul_le_mul_of_nonneg_left (S.heavy_δ_mul_log_le_one hstar) S.hW.le
          linarith
        · intro j _ hjne
          have hnot : ¬S.N < 2 * S.n j := fun h ↦ hjne (S.heavy_unique h hstar)
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ iStar) h
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ ↦ by simp only [not_lt.mpr (hex i), ↓reduceIte]]
        exact S.hW.le
    linarith
  have hpot_var : S.psiPot p₂ - S.psiPot p₁ ≤ 23 * S.W := by
    unfold psiPot; linarith
  have hR256 := S.R_ge_256
  have hW := S.hW
  nlinarith

theorem psiPotShift_le {p : Fin d → ℝ} (hp : IsSimplex p) :
    (100 : ℝ) / 39 * S.psiPotShift p ≤ (1 : ℝ) / 4 * S.R * S.W :=
  S.psiPot_diff_le (fun _ ↦ le_rfl) hp

end StarData

end Papers.arxiv_2602_10337

end
