module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Quantitative Stability of the
   Betke-Henk-Wills Conjecture", arXiv:2602.06662 (v1), https://arxiv.org/abs/2602.06662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06662.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Stability for $L_p$ Deformations

Formalization of Section 6 of Chao Wang, *Quantitative Stability of the Betke-Henk-Wills
Conjecture*, `arXiv:2602.06662v1` (`V2.tex:260-294`):
- `lpBoxBody`: the $L_p$-deformed box $K_p(\alpha) = \{x \in \mathbb{R}^d :
  \sum_{i=1}^d |x_i / \alpha_i|^p \le 1\}$ for $p \ge 1$ and $\alpha_i > 0$.
- `lpHullThreshold`: the threshold
  $p_0 = \ln d / \min_i \ln(\alpha_i / \lfloor \alpha_i \rfloor)$.
- `lpBoxBody_inter_stdLattice_eq_of_ge`, `convexHull_lpBoxBody_inter_stdLattice_eq`, and
  `latticePointCount_lpBoxBody_eq`: integer hull and lattice point count stability
  $\mathrm{conv}(K_p(\alpha) \cap \mathbb{Z}^d) = \mathrm{conv}(K_0(\alpha) \cap \mathbb{Z}^d)$
  and $G(K_p(\alpha), \mathbb{Z}^d) = G(K_0(\alpha), \mathbb{Z}^d)$ for all $p \ge p_0$.
- `lpHullThreshold_sharp`: sharpness of $p_0$ in the equilateral case $\alpha_i = a$: for every
  $1 \le p < p_0$, both the lattice point count strictly drops and the integer hull strictly
  shrinks.
- `lpBoxBody_inter_stdLattice_eq_general` and `lpBoxBody_inter_stdLattice_eq_of_lt_one`:
  extension to mixed semi-axes allowing coordinates with $0 < \alpha_i < 1$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2602_06662

/-! ### $L_p$-deformed boxes $K_p(\alpha)$ -/

/-- The $L_p$-deformed box $K_p(\alpha) = \{x \in \mathbb{R}^d :
\sum_{i=1}^d |x_i / \alpha_i|^p \le 1\}$ for $p \ge 1$ and $\alpha_i > 0$. -/
noncomputable def lpBoxBody {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, |x i / α i| ^ p ≤ 1}
  convex' := by
    intro x hx y hy a b ha hb hab
    have hp_pos : 0 < p := by linarith
    let f : Fin d → ℝ := fun i ↦ a * (x i / α i)
    let g : Fin d → ℝ := fun i ↦ b * (y i / α i)
    have hfg : ∀ i : Fin d, ((a • x + b • y) i) / α i = f i + g i := by
      intro i
      simp only [f, g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hf_sum : ∑ i : Fin d, |f i| ^ p ≤ a ^ p := by
      calc ∑ i : Fin d, |f i| ^ p
          = ∑ i : Fin d, a ^ p * |x i / α i| ^ p := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [f, abs_mul, abs_of_nonneg ha]
            exact Real.mul_rpow ha (abs_nonneg _)
        _ = a ^ p * ∑ i : Fin d, |x i / α i| ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ a ^ p * 1 := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ha p)
        _ = a ^ p := mul_one _
    have hg_sum : ∑ i : Fin d, |g i| ^ p ≤ b ^ p := by
      calc ∑ i : Fin d, |g i| ^ p
          = ∑ i : Fin d, b ^ p * |y i / α i| ^ p := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [g, abs_mul, abs_of_nonneg hb]
            exact Real.mul_rpow hb (abs_nonneg _)
        _ = b ^ p * ∑ i : Fin d, |y i / α i| ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ b ^ p * 1 := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hb p)
        _ = b ^ p := mul_one _
    have hf_norm : (∑ i : Fin d, |f i| ^ p) ^ (1 / p) ≤ a := by
      calc (∑ i : Fin d, |f i| ^ p) ^ (1 / p)
          ≤ (a ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hf_sum (one_div_nonneg.2 hp_pos.le)
        _ = a ^ (p * (1 / p)) := (Real.rpow_mul ha p (1 / p)).symm
        _ = a ^ (1 : ℝ) := by rw [mul_one_div_cancel hp_pos.ne']
        _ = a := Real.rpow_one a
    have hg_norm : (∑ i : Fin d, |g i| ^ p) ^ (1 / p) ≤ b := by
      calc (∑ i : Fin d, |g i| ^ p) ^ (1 / p)
          ≤ (b ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hg_sum (one_div_nonneg.2 hp_pos.le)
        _ = b ^ (p * (1 / p)) := (Real.rpow_mul hb p (1 / p)).symm
        _ = b ^ (1 : ℝ) := by rw [mul_one_div_cancel hp_pos.ne']
        _ = b := Real.rpow_one b
    have hmink : (∑ i : Fin d, |f i + g i| ^ p) ^ (1 / p) ≤ 1 := by
      calc (∑ i : Fin d, |f i + g i| ^ p) ^ (1 / p)
          ≤ (∑ i : Fin d, |f i| ^ p) ^ (1 / p) + (∑ i : Fin d, |g i| ^ p) ^ (1 / p) :=
            Real.Lp_add_le Finset.univ f g hp
        _ ≤ a + b := add_le_add hf_norm hg_norm
        _ = 1 := hab
    have hS_nonneg : 0 ≤ ∑ i : Fin d, |f i + g i| ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow : ∑ i : Fin d, |f i + g i| ^ p ≤ 1 := by
      calc ∑ i : Fin d, |f i + g i| ^ p
          = (∑ i : Fin d, |f i + g i| ^ p) ^ ((1 / p) * p) := by
            rw [one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ = ((∑ i : Fin d, |f i + g i| ^ p) ^ (1 / p)) ^ p :=
            Real.rpow_mul hS_nonneg (1 / p) p
        _ ≤ (1 : ℝ) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg hS_nonneg _) hmink hp_pos.le
        _ = 1 := Real.one_rpow p
    rw [Set.mem_ofPred_eq]
    simpa only [hfg] using hpow
  isCompact' := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, |x i / α i| ^ p ≤ 1} ⊆
        (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      rw [SetLike.mem_coe, mem_boxBody_iff]
      intro i
      have hx' : ∑ j : Fin d, |x j / α j| ^ p ≤ 1 := hx
      have hterm : |x i / α i| ^ p ≤ 1 :=
        (Finset.single_le_sum (f := fun j ↦ |x j / α j| ^ p)
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)).trans hx'
      have hratio : |x i / α i| ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hlt : 1 < |x i / α i| ^ p := Real.one_lt_rpow hgt (by linarith)
        linarith
      rw [abs_div, abs_of_pos (hα i)] at hratio
      exact (div_le_one (hα i)).1 hratio
    have hterm_cont : ∀ i : Fin d,
        Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i / α i| ^ p) := by
      intro i
      have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
        (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
      exact ((hcoord.div_const (α i)).abs).rpow_const (fun _ ↦ Or.inr (by linarith))
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x i / α i| ^ p) := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty =>
        simpa using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)))
      | @insert a s ha ih =>
        have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ insert a s, |x i / α i| ^ p) =
            fun x ↦ |x a / α a| ^ p + ∑ i ∈ s, |x i / α i| ^ p := by
          ext x
          exact Finset.sum_insert ha
        rw [heq]
        exact (hterm_cont a).add ih
    have hclosed : IsClosed
        {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, |x i / α i| ^ p ≤ 1} :=
      isClosed_Iic.preimage hcont
    exact (boxBody α hα).isCompact.of_isClosed_subset hclosed hsub
  nonempty' := ⟨0, by simp [Real.zero_rpow (by linarith : p ≠ 0)]⟩

@[simp]
theorem mem_lpBoxBody_iff {d : ℕ} {p : ℝ} {hp : 1 ≤ p} {α : Fin d → ℝ}
    {hα : ∀ i, 0 < α i} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpBoxBody p hp α hα ↔ ∑ i : Fin d, |x i / α i| ^ p ≤ 1 :=
  Iff.rfl

/-- Every $L_p$-deformed box $K_p(\alpha)$ is $o$-symmetric. -/
theorem isOriginSymmetric_lpBoxBody {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) :
    IsOriginSymmetric (lpBoxBody p hp α hα) := by
  intro x hx
  rw [mem_lpBoxBody_iff] at hx ⊢
  simpa [neg_div] using hx

/-- Every $L_p$-deformed box $K_p(\alpha)$ is contained in the axis-aligned box
$K_0(\alpha)$ (`V2.tex:279`). -/
theorem lpBoxBody_le_boxBody {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) :
    lpBoxBody p hp α hα ≤ boxBody α hα := by
  intro x hx
  rw [mem_lpBoxBody_iff] at hx
  rw [mem_boxBody_iff]
  intro i
  have hterm : |x i / α i| ^ p ≤ 1 :=
    (Finset.single_le_sum (f := fun j ↦ |x j / α j| ^ p)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)).trans hx
  have hratio : |x i / α i| ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt : 1 < |x i / α i| ^ p := Real.one_lt_rpow hgt (by linarith)
    linarith
  rw [abs_div, abs_of_pos (hα i)] at hratio
  exact (div_le_one (hα i)).1 hratio

/-! ### Threshold for integer hull stability (`V2.tex:265-294`) -/

/-- The sharp threshold $p_0 = \ln d / \min_i \ln(\alpha_i / \lfloor \alpha_i \rfloor)$
for integer hull stability of $L_p$-deformed boxes (`V2.tex:272`). -/
@[expose] noncomputable def lpHullThreshold {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) : ℝ :=
  Real.log d /
    Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ Real.log (α i / (⌊α i⌋₊ : ℝ)))

lemma lpHullThreshold_def {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ) :
    lpHullThreshold hd α =
      Real.log d /
        Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (fun i ↦ Real.log (α i / (⌊α i⌋₊ : ℝ))) :=
  rfl

private lemma log_div_natFloor_pos {x : ℝ} (hx1 : 1 < x) (hx_not_int : ¬∃ n : ℕ, x = n) :
    0 < Real.log (x / (⌊x⌋₊ : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.2 (Nat.floor_pos.2 hx1.le)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_ne : (⌊x⌋₊ : ℝ) ≠ x := fun h ↦ hx_not_int ⟨⌊x⌋₊, h.symm⟩
  have hfl_lt : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne hfl_le hfl_ne
  exact Real.log_pos ((one_lt_div hfl_pos).2 hfl_lt)

private lemma natFloor_div_rpow_le_inv_card {x p c : ℝ} {m : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hx1 : 1 < x) (hc_le : c ≤ Real.log (x / (⌊x⌋₊ : ℝ))) (hpc : Real.log m ≤ p * c) :
    ((⌊x⌋₊ : ℝ) / x) ^ p ≤ (m : ℝ)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.2 (Nat.floor_pos.2 hx1.le)
  have hratio_pos : 0 < (⌊x⌋₊ : ℝ) / x := div_pos hfl_pos hx0
  have hinv_eq : (⌊x⌋₊ : ℝ) / x = (x / (⌊x⌋₊ : ℝ))⁻¹ := (inv_div x (⌊x⌋₊ : ℝ)).symm
  have hlog_le : Real.log ((⌊x⌋₊ : ℝ) / x) ≤ -c := by
    rw [hinv_eq, Real.log_inv]
    linarith
  have hmul_le : Real.log ((⌊x⌋₊ : ℝ) / x) * p ≤ Real.log ((m : ℝ)⁻¹) := by
    rw [Real.log_inv]
    have h1 : Real.log ((⌊x⌋₊ : ℝ) / x) * p ≤ (-c) * p :=
      mul_le_mul_of_nonneg_right hlog_le hp.le
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  calc ((⌊x⌋₊ : ℝ) / x) ^ p
      = Real.exp (Real.log ((⌊x⌋₊ : ℝ) / x) * p) := Real.rpow_def_of_pos hratio_pos p
    _ ≤ Real.exp (Real.log ((m : ℝ)⁻¹)) := Real.exp_le_exp.2 hmul_le
    _ = (m : ℝ)⁻¹ := Real.exp_log (inv_pos.2 hm_pos)

private lemma abs_coord_le_natFloor_of_mem_boxBody_stdLattice {d : ℕ} {α : Fin d → ℝ}
    {hα : ∀ i, 0 < α i} {x : EuclideanSpace ℝ (Fin d)}
    (hxK : x ∈ boxBody α hα) (hxL : x ∈ stdLattice d) (i : Fin d) :
    |x i| ≤ (⌊α i⌋₊ : ℝ) := by
  obtain ⟨z, hz⟩ := (mem_stdLattice_iff.1 hxL) i
  have habs : |(z : ℝ)| ≤ α i := by simpa [hz] using (mem_boxBody_iff.1 hxK) i
  have hnat_eq : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hnat : (z.natAbs : ℝ) ≤ α i := hnat_eq.trans_le habs
  have hle_real : (z.natAbs : ℝ) ≤ (⌊α i⌋₊ : ℝ) := Nat.cast_le.2 (Nat.le_floor hnat)
  simpa [hz, hnat_eq] using hle_real

private lemma coord_eq_zero_of_lt_one_of_mem_boxBody_stdLattice {d : ℕ} {α : Fin d → ℝ}
    {hα : ∀ i, 0 < α i} {x : EuclideanSpace ℝ (Fin d)}
    (hxK : x ∈ boxBody α hα) (hxL : x ∈ stdLattice d) {i : Fin d} (hαi : α i < 1) :
    x i = 0 := by
  have hle := abs_coord_le_natFloor_of_mem_boxBody_stdLattice hxK hxL i
  rw [Nat.floor_eq_zero.2 hαi, Nat.cast_zero] at hle
  exact abs_nonpos_iff.1 hle

/-- Positivity of the stability threshold $p_0 > 0$ when $d \ge 2$ and every semi-axis
$\alpha_i > 1$ is non-integral. -/
theorem lpHullThreshold_pos {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα_nonint : ∀ i, 1 < α i ∧ ¬∃ n : ℕ, α i = n) :
    0 < lpHullThreshold (by omega) α := by
  rw [lpHullThreshold_def]
  have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hinf_pos : 0 < Finset.univ.inf' hne (fun i ↦ Real.log (α i / (⌊α i⌋₊ : ℝ))) := by
    rw [Finset.lt_inf'_iff hne]
    intro i _
    exact log_div_natFloor_pos (hα_nonint i).1 (hα_nonint i).2
  exact div_pos hlogd hinf_pos

/-- **Theorem 7 (Lattice Point Coincidence above Threshold)** (`V2.tex:265-274`):
for $d \ge 2$, non-integral semi-axes $\alpha_i > 1$, and $p \ge p_0$, the $L_p$-deformed box
and the axis-aligned box contain the exact same integer lattice points. -/
theorem lpBoxBody_inter_stdLattice_eq_of_ge {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hα_nonint : ∀ i, 1 < α i ∧ ¬∃ n : ℕ, α i = n)
    {p : ℝ} (hp : 1 ≤ p) (hp_ge : lpHullThreshold (by omega) α ≤ p) :
    ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) =
      (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Set.Subset.antisymm (Set.inter_subset_inter_left _ (lpBoxBody_le_boxBody p hp α hα)) ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [SetLike.mem_coe, mem_lpBoxBody_iff]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set c : ℝ := Finset.univ.inf' hne (fun j ↦ Real.log (α j / (⌊α j⌋₊ : ℝ)))
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff hne]
    intro i _
    exact log_div_natFloor_pos (hα_nonint i).1 (hα_nonint i).2
  have hpc : Real.log d ≤ p * c := by
    rw [lpHullThreshold_def] at hp_ge
    exact (div_le_iff₀ hc_pos).1 hp_ge
  have hp_pos : 0 < p := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  calc ∑ i : Fin d, |x i / α i| ^ p
      ≤ ∑ i : Fin d, ((⌊α i⌋₊ : ℝ) / α i) ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : |x i / α i| ≤ (⌊α i⌋₊ : ℝ) / α i := by
          rw [abs_div, abs_of_pos (hα i)]
          exact div_le_div_of_nonneg_right
            (abs_coord_le_natFloor_of_mem_boxBody_stdLattice hx.1 hx.2 i) (hα i).le
        exact Real.rpow_le_rpow (abs_nonneg _) hle hp_pos.le
    _ ≤ ∑ _i : Fin d, (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact natFloor_div_rpow_le_inv_card (by omega) hp_pos (hα_nonint i).1
          (Finset.inf'_le _ (Finset.mem_univ i)) hpc
    _ = (d : ℝ) * (d : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hd_ne

/-- **Theorem 7 (Threshold for Integer Hull Stability)** (`V2.tex:265-274`):
for $d \ge 2$, non-integral semi-axes $\alpha_i > 1$, and $p \ge p_0$, the integer hull
$\mathrm{conv}(K_p(\alpha) \cap \mathbb{Z}^d)$ coincides with
$\mathrm{conv}(K_0(\alpha) \cap \mathbb{Z}^d)$. -/
theorem convexHull_lpBoxBody_inter_stdLattice_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hα_nonint : ∀ i, 1 < α i ∧ ¬∃ n : ℕ, α i = n)
    {p : ℝ} (hp : 1 ≤ p) (hp_ge : lpHullThreshold (by omega) α ≤ p) :
    convexHull ℝ ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) =
      convexHull ℝ ((boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) :=
  congr_arg (convexHull ℝ) (lpBoxBody_inter_stdLattice_eq_of_ge hd hα hα_nonint hp hp_ge)

/-- **Theorem 7 (Lattice Point Enumerator Stability)** (`V2.tex:270`):
for $d \ge 2$, non-integral semi-axes $\alpha_i > 1$, and $p \ge p_0$,
$G(K_p(\alpha), \mathbb{Z}^d) = G(K_0(\alpha), \mathbb{Z}^d)$. -/
theorem latticePointCount_lpBoxBody_eq {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (hα_nonint : ∀ i, 1 < α i ∧ ¬∃ n : ℕ, α i = n)
    {p : ℝ} (hp : 1 ≤ p) (hp_ge : lpHullThreshold (by omega) α ≤ p) :
    latticePointCount (stdLattice d) (lpBoxBody p hp α hα) =
      latticePointCount (stdLattice d) (boxBody α hα) := by
  rw [latticePointCount_def, latticePointCount_def,
    lpBoxBody_inter_stdLattice_eq_of_ge hd hα hα_nonint hp hp_ge]

/-- **Sharpness of the Threshold $p_0$** (`V2.tex:271-273`): in the equilateral case
$\alpha_i = a$ with $d \ge 2$ and non-integral $a > 1$, for every $1 \le p < p_0$:
1. The corner lattice point $z_0 = (\lfloor a \rfloor, \dots, \lfloor a \rfloor)$ lies in
   $K_0(\alpha) \cap \mathbb{Z}^d$ but not in $K_p(\alpha) \cap \mathbb{Z}^d$, so
   $G(K_p(\alpha), \mathbb{Z}^d) < G(K_0(\alpha), \mathbb{Z}^d)$.
2. Every $w \in K_p(\alpha) \cap \mathbb{Z}^d$ satisfies $\sum_i w_i < d \lfloor a \rfloor$,
   hence $\mathrm{conv}(K_p(\alpha) \cap \mathbb{Z}^d) \ne
   \mathrm{conv}(K_0(\alpha) \cap \mathbb{Z}^d)$. -/
theorem lpHullThreshold_sharp {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 1 < a)
    (ha_not_int : ¬∃ n : ℕ, a = n) {p : ℝ} (hp : 1 ≤ p)
    (hp_lt : p < lpHullThreshold (by omega) (fun _ : Fin d ↦ a)) :
    let α : Fin d → ℝ := fun _ ↦ a
    let hα : ∀ i, 0 < α i := fun _ ↦ by linarith
    latticePointCount (stdLattice d) (lpBoxBody p hp α hα) <
        latticePointCount (stdLattice d) (boxBody α hα) ∧
      convexHull ℝ ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) ≠
        convexHull ℝ ((boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
          (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro α hα
  have hp_pos : 0 < p := by linarith
  have ha_pos : 0 < a := by linarith
  have hfl_pos : (0 : ℝ) < (⌊a⌋₊ : ℝ) := Nat.cast_pos.2 (Nat.floor_pos.2 ha.le)
  have hL_pos : 0 < Real.log (a / (⌊a⌋₊ : ℝ)) := log_div_natFloor_pos ha ha_not_int
  have hthresh_eq : lpHullThreshold (by omega) α = Real.log d / Real.log (a / (⌊a⌋₊ : ℝ)) := by
    rw [lpHullThreshold_def]
    congr 1
    exact Finset.inf'_const ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (Real.log (a / (⌊a⌋₊ : ℝ)))
  have hpL_lt : p * Real.log (a / (⌊a⌋₊ : ℝ)) < Real.log d := by
    rw [hthresh_eq] at hp_lt
    exact (lt_div_iff₀ hL_pos).1 hp_lt
  have hratio_pos : 0 < (⌊a⌋₊ : ℝ) / a := div_pos hfl_pos ha_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm_gt : (d : ℝ)⁻¹ < ((⌊a⌋₊ : ℝ) / a) ^ p := by
    have hlog_inv : Real.log ((⌊a⌋₊ : ℝ) / a) = -Real.log (a / (⌊a⌋₊ : ℝ)) := by
      rw [← inv_div a (⌊a⌋₊ : ℝ), Real.log_inv]
    have hmul_gt : Real.log ((d : ℝ)⁻¹) < Real.log ((⌊a⌋₊ : ℝ) / a) * p := by
      rw [Real.log_inv, hlog_inv]
      linarith
    calc (d : ℝ)⁻¹
        = Real.exp (Real.log ((d : ℝ)⁻¹)) := (Real.exp_log (inv_pos.2 hd_pos)).symm
      _ < Real.exp (Real.log ((⌊a⌋₊ : ℝ) / a) * p) := Real.exp_lt_exp.2 hmul_gt
      _ = ((⌊a⌋₊ : ℝ) / a) ^ p := (Real.rpow_def_of_pos hratio_pos p).symm
  have hsum_gt : 1 < ∑ _i : Fin d, ((⌊a⌋₊ : ℝ) / a) ^ p := by
    calc (1 : ℝ)
        = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd_pos.ne').symm
      _ < (d : ℝ) * ((⌊a⌋₊ : ℝ) / a) ^ p := mul_lt_mul_of_pos_left hterm_gt hd_pos
      _ = ∑ _i : Fin d, ((⌊a⌋₊ : ℝ) / a) ^ p := by simp
  let z₀ : EuclideanSpace ℝ (Fin d) :=
    (stdLatticeEquiv d (fun _ : Fin d ↦ (⌊a⌋₊ : ℤ)) : EuclideanSpace ℝ (Fin d))
  have hz₀_coord : ∀ i : Fin d, z₀ i = (⌊a⌋₊ : ℝ) := by
    intro i
    simp [z₀]
  have hz₀_box : z₀ ∈ (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨?_, (stdLatticeEquiv d _).2⟩
    rw [SetLike.mem_coe, mem_boxBody_iff]
    intro i
    rw [hz₀_coord i, abs_of_nonneg hfl_pos.le]
    exact Nat.floor_le ha_pos.le
  have hz₀_not_lp : z₀ ∉ (lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [SetLike.mem_coe, mem_lpBoxBody_iff, not_le]
    have heq_sum : ∑ i : Fin d, |z₀ i / α i| ^ p = ∑ _i : Fin d, ((⌊a⌋₊ : ℝ) / a) ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hz₀_coord i, abs_of_nonneg hratio_pos.le]
    rw [heq_sum]
    exact hsum_gt
  refine ⟨?_, ?_⟩
  · refine latticePointCount_lt_of_ssubset (stdLattice d) ?_
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨Set.inter_subset_inter_left _ (lpBoxBody_le_boxBody p hp α hα), ?_⟩
    intro heq
    have : z₀ ∈ (lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [heq]
      exact hz₀_box
    exact hz₀_not_lp this.1
  · let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : Fin d, x i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
    have hφ_z₀ : φ z₀ = (d : ℝ) * (⌊a⌋₊ : ℝ) := by
      simp [φ, hz₀_coord]
    have hφ_lt : ∀ w ∈ (lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))), φ w < (d : ℝ) * (⌊a⌋₊ : ℝ) := by
      intro w hw
      have hw_box : w ∈ boxBody α hα := lpBoxBody_le_boxBody p hp α hα hw.1
      have hw_coord_le : ∀ i : Fin d, w i ≤ (⌊a⌋₊ : ℝ) := by
        intro i
        exact (le_abs_self (w i)).trans
          (abs_coord_le_natFloor_of_mem_boxBody_stdLattice hw_box hw.2 i)
      have hnot_all_eq : ¬∀ i : Fin d, w i = (⌊a⌋₊ : ℝ) := by
        intro hall
        have hw_lp : ∑ i : Fin d, |w i / α i| ^ p ≤ 1 := (mem_lpBoxBody_iff.1 hw.1)
        have heq_sum : ∑ i : Fin d, |w i / α i| ^ p =
            ∑ _i : Fin d, ((⌊a⌋₊ : ℝ) / a) ^ p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hall i, abs_of_nonneg hratio_pos.le]
        rw [heq_sum] at hw_lp
        linarith
      push Not at hnot_all_eq
      obtain ⟨i₀, hi₀_ne⟩ := hnot_all_eq
      have hi₀_lt : w i₀ < (⌊a⌋₊ : ℝ) := lt_of_le_of_ne (hw_coord_le i₀) hi₀_ne
      calc φ w = ∑ i : Fin d, w i := rfl
        _ < ∑ _i : Fin d, (⌊a⌋₊ : ℝ) :=
            Finset.sum_lt_sum (fun i _ ↦ hw_coord_le i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
        _ = (d : ℝ) * (⌊a⌋₊ : ℝ) := by simp
    have hconv_lt : convexHull ℝ ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        {x : EuclideanSpace ℝ (Fin d) | φ x < (d : ℝ) * (⌊a⌋₊ : ℝ)} :=
      convexHull_min hφ_lt ((convex_Iio _).linear_preimage φ)
    intro heq
    have hz₀_hull : z₀ ∈ convexHull ℝ ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [heq]
      exact subset_convexHull ℝ _ hz₀_box
    have hlt := hconv_lt hz₀_hull
    rw [Set.mem_ofPred_eq, hφ_z₀] at hlt
    exact lt_irrefl _ hlt

/-! ### Mixed semi-axes with coordinates in `(0, 1)` -/

/-- When every semi-axis satisfies $0 < \alpha_i < 1$, the only lattice point in either
$K_p(\alpha)$ or $K_0(\alpha)$ is the origin, so $K_p(\alpha) \cap \mathbb{Z}^d =
K_0(\alpha) \cap \mathbb{Z}^d$ for all $p \ge 1$. -/
theorem lpBoxBody_inter_stdLattice_eq_of_lt_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hα_lt : ∀ i, α i < 1) {p : ℝ} (hp : 1 ≤ p) :
    ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) =
      (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Set.Subset.antisymm (Set.inter_subset_inter_left _ (lpBoxBody_le_boxBody p hp α hα)) ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [SetLike.mem_coe, mem_lpBoxBody_iff]
  have hzero : ∀ i : Fin d, x i = 0 :=
    fun i ↦ coord_eq_zero_of_lt_one_of_mem_boxBody_stdLattice hx.1 hx.2 (hα_lt i)
  simp [hzero, Real.zero_rpow (by linarith : p ≠ 0)]

/-- Extension of Theorem 7 to mixed semi-axes where each coordinate satisfies either
$0 < \alpha_i < 1$ (forcing $z_i = 0$ for all $z \in K_0(\alpha) \cap \mathbb{Z}^d$) or
$\alpha_i > 1$ with $\alpha_i \notin \mathbb{Z}$, restricting the threshold to the active index
set $I = \{i : \alpha_i > 1\}$. -/
theorem lpBoxBody_inter_stdLattice_eq_general {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (hα_split : ∀ i, α i < 1 ∨ (1 < α i ∧ ¬∃ n : ℕ, α i = n))
    (hI : (Finset.univ.filter fun i : Fin d ↦ 1 < α i).Nonempty)
    {p : ℝ} (hp : 1 ≤ p)
    (hp_ge : Real.log ((Finset.univ.filter fun i : Fin d ↦ 1 < α i).card : ℝ) /
      (Finset.univ.filter fun i : Fin d ↦ 1 < α i).inf' hI
        (fun i ↦ Real.log (α i / (⌊α i⌋₊ : ℝ))) ≤ p) :
    ((lpBoxBody p hp α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d)))) =
      (boxBody α hα : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Set.Subset.antisymm (Set.inter_subset_inter_left _ (lpBoxBody_le_boxBody p hp α hα)) ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [SetLike.mem_coe, mem_lpBoxBody_iff]
  set I : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 1 < α i
  set c : ℝ := I.inf' hI (fun j ↦ Real.log (α j / (⌊α j⌋₊ : ℝ)))
  have hI_prop : ∀ i ∈ I, 1 < α i ∧ ¬∃ n : ℕ, α i = n := by
    intro i hi
    have hgt : 1 < α i := (Finset.mem_filter.1 hi).2
    rcases hα_split i with hlt | hnonint
    · linarith
    · exact hnonint
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact log_div_natFloor_pos (hI_prop i hi).1 (hI_prop i hi).2
  have hpc : Real.log (I.card : ℝ) ≤ p * c := (div_le_iff₀ hc_pos).1 hp_ge
  have hp_pos : 0 < p := by linarith
  have hcard_pos : 0 < I.card := Finset.card_pos.2 hI
  have hcard_ne : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hcard_pos.ne'
  have hsum_eq : ∑ i : Fin d, |x i / α i| ^ p = ∑ i ∈ I, |x i / α i| ^ p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiI ↦ ?_
    have hnot_gt : ¬(1 < α i) := fun hgt ↦ hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩)
    have hlt1 : α i < 1 := (hα_split i).resolve_right (fun h ↦ hnot_gt h.1)
    have hxi0 : x i = 0 := coord_eq_zero_of_lt_one_of_mem_boxBody_stdLattice hx.1 hx.2 hlt1
    simp [hxi0, Real.zero_rpow hp_pos.ne']
  rw [hsum_eq]
  calc ∑ i ∈ I, |x i / α i| ^ p
      ≤ ∑ i ∈ I, ((⌊α i⌋₊ : ℝ) / α i) ^ p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : |x i / α i| ≤ (⌊α i⌋₊ : ℝ) / α i := by
          rw [abs_div, abs_of_pos (hα i)]
          exact div_le_div_of_nonneg_right
            (abs_coord_le_natFloor_of_mem_boxBody_stdLattice hx.1 hx.2 i) (hα i).le
        exact Real.rpow_le_rpow (abs_nonneg _) hle hp_pos.le
    _ ≤ ∑ _i ∈ I, ((I.card : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact natFloor_div_rpow_le_inv_card hcard_pos hp_pos (hI_prop i hi).1
          (Finset.inf'_le _ hi) hpc
    _ = (I.card : ℝ) * ((I.card : ℝ))⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hcard_ne

end Papers.arxiv_2602_06662
