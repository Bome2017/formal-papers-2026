module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongmeng Xi, "A very short unified proof of
   Dar's conjecture and Log-Brunn--Minkowski in the plane", arXiv:2609.08495,
   https://arxiv.org/abs/2609.08495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08495/README.md.
-/

public import Papers.arxiv_2609_08495.Defs
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar Unified $L_p$-Brunn--Minkowski Inequality (`arXiv:2609.08495`, Theorem 1.1)

This module formalizes the three-step unified proof of Theorem 1.1 in Section 2 of Dongmeng Xi,
*A very short unified proof of Dar's conjecture and Log-Brunn--Minkowski in the plane*:

- **Step 1 (`lpRatio_le_max_endpoints`, `add_smul_le_lpRatio_smul_lpMeanBody`)**: for every
  $p \in [-\infty, 0]$ and $\mu > 0$, $s \mapsto (s + \mu) / \mathrm{lpMeanVal}(p, s, 1)$ is
  quasiconvex on $(0, \infty)$ and attains its maximum on $[r, R]$ at $t \in \{r, R\}$, yielding
  $K + \mu L \subseteq C \cdot M_p$ for bodies $K, L$ in dilation position.
- **Step 2 (`mixedArea_lpMeanBody_le`, `sqrt_volume_mul_le_mixedArea`,
  `volumeReal_add_smul_le_sq_mul_lpMeanBody`)**: monotonicity of planar mixed area and the
  planar Aleksandrov--Fenchel inequality yield $C |M_p| \ge V(M_p, K + \mu L) \ge
  |M_p|^{1/2} |K + \mu L|^{1/2}$, hence $|K + \mu L| \le C^2 |M_p|$.
- **Step 3 (`volumeReal_add_smul_ge_bonnesen`)**: the planar relative Bonnesen inequality gives
  $|K + \mu L| \ge (t + \mu)(|K|/t + \mu |L|)$ for every $t \in [r, R]$.
- **Main theorem (`main_lp_brunn_minkowski_fin_two`)**: combining the three steps proves the
  unified planar $L_p$-Brunn--Minkowski inequality under standard Lean axioms only.
-/

public section

noncomputable section

open ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_08495

/-! ### Quasiconvex ratio bound and dilation-position inclusion -/

/-- The ratio $(s + \mu) / \mathrm{lpMeanVal}(p, s, 1)$ controlling the dilation constant
between $K + \mu L$ and the $L_p$-mean body. -/
def lpRatio (p : EReal) (mu s : ℝ) : ℝ := (s + mu) / lpMeanVal p s 1

/-- Definitional unfolding of `lpRatio`. -/
theorem lpRatio_def (p : EReal) (mu s : ℝ) : lpRatio p mu s = (s + mu) / lpMeanVal p s 1 := by
  unfold lpRatio; rfl

/-- Positivity of `lpRatio` for $p \le 0$, $\mu > 0$, and $s > 0$. -/
theorem lpRatio_pos {p : EReal} (hp : p ≤ 0) {mu s : ℝ} (hmu : 0 < mu) (hs : 0 < s) :
    0 < lpRatio p mu s := by
  rw [lpRatio_def]; exact div_pos (add_pos hs hmu) (lpMeanVal_pos hp hs zero_lt_one)

/-- Squaring `lpRatio` expresses its denominator as `lpPrefactor`. -/
theorem lpRatio_sq (p : EReal) (mu s : ℝ) :
    (lpRatio p mu s) ^ 2 = (s + mu) ^ 2 / lpPrefactor p s := by
  rw [lpRatio_def, lpPrefactor_def, div_pow]

/-- Logarithmic derivative of `s ↦ lpRatio (q : EReal) mu s` for `q < 0`, `mu > 0`, `s > 0`. -/
private lemma hasDerivAt_log_lpRatio_neg {q mu s : ℝ} (hq : q < 0) (hmu : 0 < mu) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x + mu) - (1 / q) * Real.log ((x ^ q + 1) / 2))
      ((1 - mu * s ^ (q - 1)) / ((s + mu) * (s ^ q + 1))) s := by
  have hs_mu : 0 < s + mu := add_pos hs hmu
  have hsq_pos : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  have hbase : 0 < (s ^ q + 1) / 2 := by linarith
  have hsq1 : s ^ q + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + mu)) (1 / (s + mu)) s := by
    simpa [one_div] using ((hasDerivAt_id s).add_const mu).log hs_mu.ne'
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / q) * Real.log ((x ^ q + 1) / 2))
      (s ^ (q - 1) / (s ^ q + 1)) s := by
    have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ q + 1) / 2) (q * s ^ (q - 1) / 2) s :=
      ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).add_const 1).div_const 2
    convert (hpow.log hbase.ne').const_mul (1 / q) using 1
    field_simp [hq.ne, hsq1]
  convert hd1.sub hd2 using 1
  have hs_mul : s * s ^ (q - 1) = s ^ q := by
    rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring
  field_simp [hs_mu.ne', hsq1]
  linear_combination hs_mul

/-- Quasiconvexity of `s ↦ lpRatio p mu s` on `(0, ∞)` for `p ≤ 0` and `mu > 0`: its maximum on
`[r, R]` is attained at one of the endpoints `r` or `R`. -/
theorem lpRatio_le_max_endpoints {p : EReal} (hp : p ≤ 0) {mu r s R : ℝ}
    (hmu : 0 < mu) (hr : 0 < r) (hrs : r ≤ s) (hsR : s ≤ R) :
    lpRatio p mu s ≤ max (lpRatio p mu r) (lpRatio p mu R) := by
  have hs : 0 < s := hr.trans_le hrs
  have hR : 0 < R := hs.trans_le hsR
  rcases ereal_le_zero_cases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · simp only [lpRatio_def, lpMeanVal_bot]
    by_cases hs1 : s ≤ 1
    · refine le_max_of_le_left ?_
      rw [min_eq_left hs1, min_eq_left (hrs.trans hs1), div_le_div_iff₀ hs hr]; nlinarith
    · push Not at hs1
      refine le_max_of_le_right ?_
      rw [min_eq_right hs1.le, min_eq_right (hs1.le.trans hsR)]; linarith
  · simp only [lpRatio_def, lpMeanVal_zero, mul_one]
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsR' : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    by_cases hsmu : s ≤ mu
    · refine le_max_of_le_left ?_
      rw [div_le_div_iff₀ hss hsr]
      have hle1 : Real.sqrt r ≤ Real.sqrt s := Real.sqrt_le_sqrt hrs
      have hle2 : Real.sqrt r * Real.sqrt s ≤ mu :=
        ((mul_le_mul_of_nonneg_right hle1 hss.le).trans_eq (Real.mul_self_sqrt hs.le)).trans hsmu
      have hr_sq := Real.mul_self_sqrt hr.le
      have hs_sq := Real.mul_self_sqrt hs.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hle2)]
    · push Not at hsmu
      refine le_max_of_le_right ?_
      rw [div_le_div_iff₀ hss hsR']
      have hle1 : Real.sqrt s ≤ Real.sqrt R := Real.sqrt_le_sqrt hsR
      have hle2 : mu ≤ Real.sqrt s * Real.sqrt R :=
        (hsmu.le.trans_eq (Real.mul_self_sqrt hs.le).symm).trans
          (mul_le_mul_of_nonneg_left hle1 hss.le)
      have hs_sq := Real.mul_self_sqrt hs.le
      have hR_sq := Real.mul_self_sqrt hR.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hle2)]
  · let φ : ℝ → ℝ := fun x ↦ Real.log (x + mu) - (1 / q) * Real.log ((x ^ q + 1) / 2)
    have hφ_eq : ∀ x : ℝ, 0 < x → φ x = Real.log (lpRatio (q : EReal) mu x) := fun x hx ↦ by
      rw [lpRatio_def, lpMeanVal_coe_of_neg hq hx zero_lt_one, Real.one_rpow]
      have hbase : 0 < (x ^ q + 1) / 2 := by have := Real.rpow_pos_of_pos hx q; linarith
      rw [Real.log_div (add_pos hx hmu).ne' (Real.rpow_pos_of_pos hbase _).ne',
        Real.log_rpow hbase]
    let s₀ : ℝ := mu ^ (1 / (1 - q))
    have h1q : 0 < 1 - q := by linarith
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hmu _
    have hs₀_pow : mu * s₀ ^ (q - 1) = 1 := by
      dsimp [s₀]; rw [← Real.rpow_mul hmu.le]
      have hexp : 1 / (1 - q) * (q - 1) = -1 := by field_simp [h1q.ne']; ring
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hmu.ne']
    have hd_pos : ∀ x : ℝ, 0 < x → HasDerivAt φ
        ((1 - mu * x ^ (q - 1)) / ((x + mu) * (x ^ q + 1))) x :=
      fun x hx ↦ hasDerivAt_log_lpRatio_neg hq hmu hx
    have hden_pos : ∀ x : ℝ, 0 < x → 0 < (x + mu) * (x ^ q + 1) := fun x hx ↦
      mul_pos (add_pos hx hmu) (add_pos (Real.rpow_pos_of_pos hx q) zero_lt_one)
    have hanti : AntitoneOn φ (Ioc 0 s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s₀)
        (fun x hx ↦ (hd_pos x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact (hd_pos x hx.1).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Ioc] at hx; rw [(hd_pos x hx.1).deriv]
      have hpow := Real.rpow_le_rpow_of_nonpos hx.1 hx.2.le (by linarith : q - 1 ≤ 0)
      have hge1 : 1 ≤ mu * x ^ (q - 1) :=
        hs₀_pow.symm.trans_le (mul_le_mul_of_nonneg_left hpow hmu.le)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden_pos x hx.1).le
    have hmono : MonotoneOn φ (Ici s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₀)
        (fun x hx ↦ (hd_pos x (hs₀_pos.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hd_pos x (hs₀_pos.trans hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Ici] at hx; have hxpos : 0 < x := hs₀_pos.trans hx
      rw [(hd_pos x hxpos).deriv]
      have hpow := Real.rpow_le_rpow_of_nonpos hs₀_pos hx.le (by linarith : q - 1 ≤ 0)
      have hle1 : mu * x ^ (q - 1) ≤ 1 := (mul_le_mul_of_nonneg_left hpow hmu.le).trans_eq hs₀_pow
      exact div_nonneg (by linarith) (hden_pos x hxpos).le
    by_cases hss₀ : s ≤ s₀
    · refine le_max_of_le_left <| (Real.log_le_log_iff (lpRatio_pos hp hmu hs)
        (lpRatio_pos hp hmu hr)).mp ?_
      rw [← hφ_eq s hs, ← hφ_eq r hr]; exact hanti ⟨hr, hrs.trans hss₀⟩ ⟨hs, hss₀⟩ hrs
    · push Not at hss₀
      refine le_max_of_le_right <| (Real.log_le_log_iff (lpRatio_pos hp hmu hs)
        (lpRatio_pos hp hmu hR)).mp ?_
      rw [← hφ_eq s hs, ← hφ_eq R hR]; exact hmono hss₀.le (hss₀.le.trans hsR) hsR

/-- Support-function bounds `r * h_L(v) ≤ h_K(v) ≤ R * h_L(v)` from dilation position. -/
private lemma innerSupportFun_bounds_of_inDilationPosition {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hpos : InDilationPosition K L) (hR_nn : 0 ≤ relativeOutradius K L)
    (v : EuclideanSpace ℝ (Fin n)) :
    relativeInradius K L * L.innerSupportFun v ≤ K.innerSupportFun v ∧
      K.innerSupportFun v ≤ relativeOutradius K L * L.innerSupportFun v := by
  have hpos' := inDilationPosition_iff.mp hpos
  constructor
  · obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun v
    rw [← hyEq, ← real_inner_smul_left]
    exact K.inner_le_innerSupportFun v (hpos'.2.2.1 ⟨y, hy, rfl⟩)
  · obtain ⟨x, hx, hxEq⟩ := K.exists_mem_inner_eq_innerSupportFun v
    obtain ⟨y, hy, rfl⟩ := hpos'.2.2.2 hx
    rw [← hxEq, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (L.inner_le_innerSupportFun v hy) hR_nn

/-- Nontriviality of `EuclideanSpace ℝ (Fin n)` when `0 < n`. -/
private lemma nontrivial_euclideanFin {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f ⟨0, hn⟩) h; simp at h0⟩⟩

/-- For convex bodies `K, L` in dilation position, `min (r(K, L)) 1 • L` is contained in the
$L_p$-mean body `lpMeanBody p hp K L`. -/
theorem smul_le_lpMeanBody {n : ℕ} {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) :
    min (relativeInradius K L) 1 • L ≤
      lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
        (inDilationPosition_iff.mp hpos).2.1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _; rw [Subsingleton.elim x 0]; exact zero_mem_lpMeanBody p hp K L _ _
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
    have hr_pos : 0 < relativeInradius K L := relativeInradius_pos hK hL
    have hR_pos : 0 < relativeOutradius K L := relativeOutradius_pos hK hL
    have hpos' := inDilationPosition_iff.mp hpos
    let m : ℝ := min (relativeInradius K L) 1
    have hm_pos : 0 < m := lt_min hr_pos zero_lt_one
    intro x hx
    rw [← SetLike.mem_coe, ConvexBody.coe_smul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mem_lpMeanBody_iff]
    intro v
    have hLnn : 0 ≤ L.innerSupportFun v.1 := by
      simpa using L.inner_le_innerSupportFun v.1 hpos'.2.1
    have hbounds := innerSupportFun_bounds_of_inDilationPosition hpos hR_pos.le v.1
    have hmK : m * L.innerSupportFun v.1 ≤ K.innerSupportFun v.1 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hLnn).trans hbounds.1
    have hmL : m * L.innerSupportFun v.1 ≤ L.innerSupportFun v.1 := by
      simpa using mul_le_mul_of_nonneg_right (min_le_right (relativeInradius K L) 1) hLnn
    calc ⟪m • y, v.1⟫ = m * ⟪y, v.1⟫ := real_inner_smul_left y v.1 m
      _ ≤ m * L.innerSupportFun v.1 :=
          mul_le_mul_of_nonneg_left (L.inner_le_innerSupportFun v.1 hy) hm_pos.le
      _ = lpMeanVal p (m * L.innerSupportFun v.1) (m * L.innerSupportFun v.1) :=
          (lpMeanVal_self hp (mul_nonneg hm_pos.le hLnn)).symm
      _ ≤ lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) :=
          lpMeanVal_mono hp (mul_nonneg hm_pos.le hLnn) (mul_nonneg hm_pos.le hLnn) hmK hmL

/-- Positive scalar multiples preserve nonempty interior of a convex body. -/
private lemma interior_smul_nonempty {n : ℕ} {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) {c : ℝ} (hc : 0 < c) :
    (interior ((c • L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hL
  have hmem : c • x₀ ∈ Homeomorph.smulOfNeZero c hc.ne' '' interior (L : Set _) := ⟨x₀, hx₀, rfl⟩
  rw [Homeomorph.image_interior] at hmem
  have hEq : Homeomorph.smulOfNeZero c hc.ne' '' (L : Set _) =
      ((c • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ConvexBody.coe_smul]; rfl
  exact ⟨c • x₀, hEq ▸ hmem⟩

/-- The $L_p$-mean body of two planar convex bodies with nonempty interiors in dilation position
has strictly positive area. -/
theorem volumeReal_lpMeanBody_pos {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
        (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  let M := lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
    (inDilationPosition_iff.mp hpos).2.1
  have hm_pos : 0 < min (relativeInradius K L) 1 :=
    lt_min (relativeInradius_pos hK hL) zero_lt_one
  have hint : (interior (M : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    (interior_smul_nonempty hL hm_pos).mono (interior_mono (smul_le_lpMeanBody hK hL hpos hp))
  have hmv : 0 < mixedVolume (fun _ : Fin 2 ↦ M) :=
    mixedVolume_pos_of_nonempty_interior (fun _ ↦ hint)
  rwa [mixedVolume_const (n := 2) (by decide) M] at hmv

/-- Dilation-position inclusion for Minkowski combinations: for convex bodies `K, L` in dilation
position with nonempty interiors, `p ≤ 0`, and `mu > 0`,
$$K + \mu L \subseteq C \cdot \left(\frac{1}{2} \cdot K +_p \frac{1}{2} \cdot L\right),$$
where $C = \max(\mathrm{lpRatio}(p, \mu, r), \mathrm{lpRatio}(p, \mu, R))$. -/
theorem add_smul_le_lpRatio_smul_lpMeanBody {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu) :
    K + mu • L ≤
      max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L)) •
        lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1 := by
  let r := relativeInradius K L
  let R := relativeOutradius K L
  let C := max (lpRatio p mu r) (lpRatio p mu R)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _
    rw [Subsingleton.elim x 0, ← SetLike.mem_coe, ConvexBody.coe_smul]
    exact ⟨0, zero_mem_lpMeanBody p hp K L _ _, smul_zero C⟩
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
    have hr_pos : 0 < r := relativeInradius_pos hK hL
    have hR_pos : 0 < R := relativeOutradius_pos hK hL
    have hC_pos : 0 < C := lt_of_lt_of_le (lpRatio_pos hp hmu hr_pos) (le_max_left _ _)
    have hpos' := inDilationPosition_iff.mp hpos
    intro x hx
    rw [← SetLike.mem_coe, ConvexBody.coe_add, ConvexBody.coe_smul] at hx
    obtain ⟨k, hk, y, hy, rfl⟩ := hx
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← SetLike.mem_coe, ConvexBody.coe_smul]
    refine ⟨C⁻¹ • (k + mu • l), ?_, by
      dsimp; rw [smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul]⟩
    rw [SetLike.mem_coe, mem_lpMeanBody_iff]
    intro v
    have hKnn : 0 ≤ K.innerSupportFun v.1 := by
      simpa using K.inner_le_innerSupportFun v.1 hpos'.1
    have hLnn : 0 ≤ L.innerSupportFun v.1 := by
      simpa using L.inner_le_innerSupportFun v.1 hpos'.2.1
    have hbounds := innerSupportFun_bounds_of_inDilationPosition hpos hR_pos.le v.1
    have hsup : K.innerSupportFun v.1 + mu * L.innerSupportFun v.1 ≤
        C * lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) := by
      rcases eq_or_lt_of_le hLnn with hL0 | hLpos
      · have hK0 : K.innerSupportFun v.1 = 0 := by
          have hle := hbounds.2; rw [← hL0, mul_zero] at hle; exact le_antisymm hle hKnn
        rw [hK0, ← hL0, mul_zero, add_zero, lpMeanVal_self hp le_rfl, mul_zero]
      · let s := K.innerSupportFun v.1 / L.innerSupportFun v.1
        have hrs : r ≤ s := (le_div_iff₀ hLpos).mpr hbounds.1
        have hsR : s ≤ R := (div_le_iff₀ hLpos).mpr hbounds.2
        have hs_pos : 0 < s := hr_pos.trans_le hrs
        have hrat : lpRatio p mu s ≤ C := lpRatio_le_max_endpoints hp hmu hr_pos hrs hsR
        rw [lpRatio_def, div_le_iff₀ (lpMeanVal_pos hp hs_pos zero_lt_one)] at hrat
        have hmul := mul_le_mul_of_nonneg_right hrat hLpos.le
        have hLHS : (s + mu) * L.innerSupportFun v.1 =
            K.innerSupportFun v.1 + mu * L.innerSupportFun v.1 := by
          dsimp [s]; field_simp [hLpos.ne']
        have hRHS : C * lpMeanVal p s 1 * L.innerSupportFun v.1 =
            C * lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) := by
          rw [mul_assoc, ← lpMeanVal_mul_right hp hs_pos.le zero_le_one hLpos.le,
            one_mul, div_mul_cancel₀ _ hLpos.ne']
        linarith
    have hinner : ⟪k + mu • l, v.1⟫ ≤ K.innerSupportFun v.1 + mu * L.innerSupportFun v.1 := by
      rw [inner_add_left, real_inner_smul_left]
      exact add_le_add (K.inner_le_innerSupportFun v.1 hk)
        (mul_le_mul_of_nonneg_left (L.inner_le_innerSupportFun v.1 hl) hmu.le)
    rw [real_inner_smul_left]
    calc C⁻¹ * ⟪k + mu • l, v.1⟫
        ≤ C⁻¹ * (C * lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1)) :=
          mul_le_mul_of_nonneg_left (hinner.trans hsup) (inv_nonneg.mpr hC_pos.le)
      _ = lpMeanVal p (K.innerSupportFun v.1) (L.innerSupportFun v.1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- Support-function corollary of the dilation-position inclusion: for every unit vector
$v \in S^{n-1}$, $h_{K + \mu L}(v) \le C \, h_{M_p}(v)$. -/
theorem innerSupportFun_add_smul_le_lpRatio_mul {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (K + mu • L).innerSupportFun v.1 ≤
      max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L)) *
        (lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1).innerSupportFun v.1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hnorm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [Subsingleton.elim v.1 0, norm_zero] at hnorm; exact zero_ne_one hnorm
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
    have hC_pos : 0 < max (lpRatio p mu (relativeInradius K L))
        (lpRatio p mu (relativeOutradius K L)) :=
      lt_of_lt_of_le (lpRatio_pos hp hmu (relativeInradius_pos hK hL)) (le_max_left _ _)
    have hinc := add_smul_le_lpRatio_smul_lpMeanBody hK hL hpos hp hmu
    rw [innerSupportFun_le_iff]
    intro x hx
    have hx' : x ∈ max (lpRatio p mu (relativeInradius K L))
        (lpRatio p mu (relativeOutradius K L)) •
        (lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1 : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← ConvexBody.coe_smul]; exact hinc hx
    obtain ⟨y, hy, rfl⟩ := hx'
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      ((lpMeanBody p hp K L _ _).inner_le_innerSupportFun v.1 hy) hC_pos.le

/-! ### Planar mixed area and Aleksandrov--Fenchel inequality -/

/-- Planar mixed area $V(K, L)$ of two convex bodies in $\mathbb{R}^2$, defined via
`ConvexBody.mixedVolume` and `ConvexBody.afTuple`. -/
def mixedArea (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  mixedVolume (afTuple K L Fin.elim0)

/-- Definitional unfolding of `mixedArea`. -/
theorem mixedArea_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    mixedArea K L = mixedVolume (afTuple K L Fin.elim0) := by unfold mixedArea; rfl

/-- Equivalence between `mixedArea K L` and `ConvexBody.mixedVolume ![K, L]`. -/
theorem mixedArea_eq_mixedVolume_fin2 (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    mixedArea K L = mixedVolume ![K, L] := by
  rw [mixedArea_def]; congr 1; funext i; fin_cases i
  · exact afTuple_zero (n := 2) le_rfl K L Fin.elim0
  · exact afTuple_one (n := 2) le_rfl K L Fin.elim0

/-- Diagonal value of planar mixed area: $V(K, K) = |K|$. -/
@[simp] theorem mixedArea_self (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    mixedArea K K = (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) := by
  rw [mixedArea_eq_mixedVolume_fin2,
    show ![K, K] = fun _ : Fin 2 ↦ K by funext i; fin_cases i <;> rfl,
    mixedVolume_const (n := 2) (by decide) K]

/-- Symmetry of planar mixed area: $V(K, L) = V(L, K)$. -/
theorem mixedArea_comm (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    mixedArea K L = mixedArea L K := by
  rw [mixedArea_eq_mixedVolume_fin2, mixedArea_eq_mixedVolume_fin2]
  have hperm := mixedVolume_comp_perm (n := 2) ![L, K] (Equiv.swap (0 : Fin 2) 1)
  rwa [show ![L, K] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![K, L] by funext i; fin_cases i <;> rfl]
    at hperm

/-- Nonnegativity of planar mixed area. -/
theorem mixedArea_nonneg (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) : 0 ≤ mixedArea K L := by
  rw [mixedArea_def]; exact mixedVolume_nonneg _

/-- Monotonicity of planar mixed area in both arguments. -/
theorem mixedArea_mono {K₁ K₂ L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) : mixedArea K₁ L₁ ≤ mixedArea K₂ L₂ := by
  rw [mixedArea_eq_mixedVolume_fin2, mixedArea_eq_mixedVolume_fin2]
  refine mixedVolume_mono fun i ↦ ?_; fin_cases i <;> assumption

private lemma update_fin2 {α : Type*} (a b c : α) : Function.update ![a, b] 1 c = ![a, c] := by
  funext i; fin_cases i <;> rfl

/-- Positive homogeneity of planar mixed area in the second argument. -/
theorem mixedArea_smul_right (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {c : ℝ} (hc : 0 ≤ c) : mixedArea K (c • L) = c * mixedArea K L := by
  rw [mixedArea_eq_mixedVolume_fin2, mixedArea_eq_mixedVolume_fin2, ← update_fin2 K L (c • L),
    mixedVolume_update_smul ![K, L] 1 hc L, update_fin2]

/-- Minkowski additivity of planar mixed area in the second argument. -/
theorem mixedArea_add_right (K L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    mixedArea K (L₁ + L₂) = mixedArea K L₁ + mixedArea K L₂ := by
  rw [mixedArea_eq_mixedVolume_fin2, mixedArea_eq_mixedVolume_fin2, mixedArea_eq_mixedVolume_fin2,
    ← update_fin2 K L₁ (L₁ + L₂), mixedVolume_update_add ![K, L₁] 1 L₁ L₂, update_fin2,
    update_fin2]

/-- Upper mixed-area bound for the $L_p$-mean body: $V(M_p, K + \mu L) \le C |M_p|$. -/
theorem mixedArea_lpMeanBody_le {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu) :
    mixedArea
        (lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1)
        (K + mu • L) ≤
      max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L)) *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
            (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  let C := max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L))
  let M := lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
    (inDilationPosition_iff.mp hpos).2.1
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (lpRatio_pos hp hmu (relativeInradius_pos hK hL)) (le_max_left _ _)
  calc mixedArea M (K + mu • L)
      ≤ mixedArea M (C • M) :=
        mixedArea_mono le_rfl (add_smul_le_lpRatio_smul_lpMeanBody hK hL hpos hp hmu)
    _ = C * mixedArea M M := mixedArea_smul_right M M hC_pos.le
    _ = C * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M : Set _) := by
        rw [mixedArea_self]

/-- Planar Aleksandrov--Fenchel inequality in squared form: $|A| |B| \le V(A, B)^2$. -/
theorem volumeReal_mul_le_mixedArea_sq (A B : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _) *
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (B : Set _) ≤
      (mixedArea A B) ^ 2 := by
  have haf := mixedVolume_afTuple_sq_ge_mul (n := 2) le_rfl A B Fin.elim0
  rwa [← mixedArea_def A A, ← mixedArea_def B B, ← mixedArea_def A B,
    mixedArea_self A, mixedArea_self B] at haf

/-- Planar Aleksandrov--Fenchel inequality in square-root form:
$|A|^{1/2} |B|^{1/2} \le V(A, B)$. -/
theorem sqrt_volume_mul_le_mixedArea (A B : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (A : Set _)) *
      Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (B : Set _)) ≤
      mixedArea A B := by
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact Real.sqrt_le_iff.mpr ⟨mixedArea_nonneg A B, volumeReal_mul_le_mixedArea_sq A B⟩

/-- Combined mixed-area bound relating $|K + \mu L|$ and $|M_p|$:
$|K + \mu L| \le C^2 |M_p|$. -/
theorem volumeReal_add_smul_le_sq_mul_lpMeanBody {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) {p : EReal} (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K + mu • L : ConvexBody _) : Set _) ≤
      max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L)) ^ 2 *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
            (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  let C := max (lpRatio p mu (relativeInradius K L)) (lpRatio p mu (relativeOutradius K L))
  let M := lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
    (inDilationPosition_iff.mp hpos).2.1
  let vM := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (M : Set _)
  let vS := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
    ((K + mu • L : ConvexBody _) : Set _)
  have hM_pos : 0 < vM := volumeReal_lpMeanBody_pos hK hL hpos hp
  have hsq := pow_le_pow_left₀ (mixedArea_nonneg M (K + mu • L))
    (mixedArea_lpMeanBody_le hK hL hpos hp hmu) 2
  have hcomb : vM * vS ≤ vM * (C ^ 2 * vM) :=
    calc vM * vS ≤ (mixedArea M (K + mu • L)) ^ 2 := volumeReal_mul_le_mixedArea_sq M (K + mu • L)
      _ ≤ (C * vM) ^ 2 := hsq
      _ = vM * (C ^ 2 * vM) := by ring
  exact le_of_mul_le_mul_left hcomb hM_pos

/-! ### Bonnesen lower bound for $|K + \mu L|$ -/

/-- Bonnesen lower bound for the planar Minkowski sum $K + \mu L$: for convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors, $\mu > 0$, and $r(K, L) \le t \le R(K, L)$,
$$(t + \mu)\left(\frac{|K|}{t} + \mu |L|\right) \le |K + \mu L|.$$ -/
theorem volumeReal_add_smul_ge_bonnesen (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {mu t : ℝ} (hmu : 0 < mu)
    (htr : relativeInradius K L ≤ t) (htR : t ≤ relativeOutradius K L) :
    (t + mu) *
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / t +
        mu * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((K + mu • L : ConvexBody _) : Set _) := by
  let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
  let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
  have ht_pos : 0 < t := (relativeInradius_pos hK hL).trans_le htr
  have hexp := volumeReal_add_smul_fin_two K L hmu.le
  have hbon := mul_le_mul_of_nonneg_left (relative_bonnesen_fin_two K L hK hL htr htR) hmu.le
  have halg : (t + mu) * (vK / t + mu * vL) = vK + mu * (vK / t + t * vL) + mu ^ 2 * vL := by
    field_simp [ht_pos.ne']; ring
  change (t + mu) * (vK / t + mu * vL) ≤ _
  linarith

/-! ### Main Theorem: Planar Unified $L_p$-Brunn--Minkowski Inequality -/

/-- **Unified planar $L_p$-Brunn--Minkowski inequality**: for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors in dilation position, every
$p \in [-\infty, 0]$, and every $\mu > 0$,
$$\left|\frac{1}{2} \cdot K +_p \frac{1}{2} \cdot L\right|
  \ge \min_{t \in \{r, R\}}
    \left\{\left(\frac{1 + t^p}{2}\right)^{2/p} \frac{|K|/t + \mu |L|}{t + \mu}\right\},$$
where $r = r(K, L)$ and $R = R(K, L)$. -/
theorem main_lp_brunn_minkowski_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L) (p : EReal) (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu) :
    let r := relativeInradius K L
    let R := relativeOutradius K L
    min
      (lpPrefactor p r *
        (((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / r +
          mu * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) / (r + mu)))
      (lpPrefactor p R *
        (((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / R +
          mu * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) / (R + mu))) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
          (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _) := by
  intro r R
  let vK := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)
  let vL := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)
  let vM := (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
    ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
      (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set _)
  have hr_pos : 0 < r := relativeInradius_pos hK hL
  have hrR : r ≤ R := relativeInradius_le_relativeOutradius hK hL
  have hstep2 := volumeReal_add_smul_le_sq_mul_lpMeanBody hK hL hpos hp hmu
  have hbound : ∀ t : ℝ, r ≤ t → t ≤ R →
      max (lpRatio p mu r) (lpRatio p mu R) = lpRatio p mu t →
      lpPrefactor p t * ((vK / t + mu * vL) / (t + mu)) ≤ vM := by
    intro t htr htR hCt
    have ht_pos : 0 < t := hr_pos.trans_le htr
    have htm_pos : 0 < t + mu := add_pos ht_pos hmu
    have hpref_pos : 0 < lpPrefactor p t := lpPrefactor_pos hp ht_pos
    have hle : (t + mu) * (vK / t + mu * vL) ≤ (t + mu) ^ 2 / lpPrefactor p t * vM := by
      have h1 := (volumeReal_add_smul_ge_bonnesen K L hK hL hmu htr htR).trans hstep2
      change (t + mu) * (vK / t + mu * vL) ≤ max (lpRatio p mu r) (lpRatio p mu R) ^ 2 * vM at h1
      rwa [hCt, lpRatio_sq] at h1
    have hmul := mul_le_mul_of_nonneg_left hle (div_pos hpref_pos (sq_pos_of_pos htm_pos)).le
    have hLHS : lpPrefactor p t / (t + mu) ^ 2 * ((t + mu) * (vK / t + mu * vL)) =
        lpPrefactor p t * ((vK / t + mu * vL) / (t + mu)) := by field_simp [htm_pos.ne']
    have hRHS : lpPrefactor p t / (t + mu) ^ 2 * ((t + mu) ^ 2 / lpPrefactor p t * vM) = vM := by
      field_simp [htm_pos.ne', hpref_pos.ne']
    linarith
  rcases le_total (lpRatio p mu r) (lpRatio p mu R) with hle | hle
  · exact (min_le_right _ _).trans (hbound R hrR le_rfl (max_eq_right hle))
  · exact (min_le_left _ _).trans (hbound r le_rfl hrR (max_eq_left hle))

/-- Non-vacuity witness for `main_lp_brunn_minkowski_fin_two`: for `K = 2 • unitBall 2` and
`L = unitBall 2` at `p = 0` and `mu = 1`, all hypotheses hold simultaneously with
`r(K, L) = R(K, L) = 2`. -/
theorem main_lp_brunn_minkowski_fin_two_nonvacuous :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (2 : ℝ) • unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      InDilationPosition K L ∧ relativeInradius K L = 2 ∧ relativeOutradius K L = 2 ∧
      (0 : EReal) ≤ 0 ∧ (0 : ℝ) < 1 := by
  have hB : (interior (unitBall 2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    interior_unitBall_nonempty 2
  have h2 : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hpos, hr, hR⟩ := inDilationPosition_smul_unitBall_fin_two h2
  exact ⟨interior_smul_nonempty hB h2, hB, hpos, hr, hR, le_rfl, zero_lt_one⟩

end Papers.arxiv_2609_08495
