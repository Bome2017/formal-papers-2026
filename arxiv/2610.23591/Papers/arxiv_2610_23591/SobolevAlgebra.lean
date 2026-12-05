module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.FrequencyShells
public import Papers.arxiv_2610_23591.LinearOperators
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Homogeneous Sobolev Algebra, Advection, and Navier–Stokes Nonlinearity

Formalizes $\ell^1$ Fourier summability ($s > d/2$), `outerHdot`, `advectHdot`, `nseB`,
$B(u,v) = -\Pi\nabla\cdot(u\otimes v)$, `\label{lem:Lambda}` (ii), smooth correspondence, and
`\label{eqn:EZj simplified1}` (`arXiv:2610.23591`, Sections 1.2, 2.1, 3, 4).
-/

public noncomputable section
namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus TauCeti.UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

variable {d : ℕ} {s : ℝ}

/-! ### 1. Lattice Weight Summability (`s > d / 2`), Convolution, and $\ell^1$ Fourier Bounds -/

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ (r / 2)) ^ 2 = x ^ r := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; norm_num
private theorem summable_mul_and_tsum_le_of_sq {α : Type*} {a b : α → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hb0 : ∀ i, 0 ≤ b i) (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ a i * b i) ∧ (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 :=
  let hle s := Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
    (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)))
  have hs := summable_of_sum_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) hle
  ⟨hs, (pow_le_pow_left₀ (tsum_nonneg fun i ↦ mul_nonneg (ha0 i) (hb0 i))
    (hs.tsum_le_of_sum_le hle) 2).trans_eq (Real.sq_sqrt (by positivity))⟩
private theorem tsum_sq_conv_le {a b : (Fin d → ℤ) → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ m, 0 ≤ b m)
    (ha : Summable a) (hb : Summable fun m ↦ b m ^ 2) :
    (∀ n, Summable fun n₁ ↦ a n₁ * b (n - n₁)) ∧ (Summable fun n ↦ (∑' n₁, a n₁ * b (n - n₁)) ^ 2)
      ∧ ∑' n, (∑' n₁, a n₁ * b (n - n₁)) ^ 2 ≤ (∑' n₁, a n₁) ^ 2 * ∑' m, b m ^ 2 := by
  let B := ∑' m, b m ^ 2
  have h1 n₁ := ((Equiv.subRight n₁).summable_iff.mpr hb).mul_left (a n₁)
  have h1s n₁ : ∑' n, a n₁ * b (n - n₁) ^ 2 = a n₁ * B := by
    rw [tsum_mul_left]; exact congrArg (a n₁ * ·) ((Equiv.subRight n₁).tsum_eq fun m ↦ b m ^ 2)
  let F : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦ a p.1 * b (p.2 - p.1) ^ 2
  have hp1 : Summable F := (summable_prod_of_nonneg fun _ ↦ mul_nonneg (ha0 _) (sq_nonneg _)).mpr
    ⟨h1, by simpa [h1s] using ha.mul_right B⟩
  have hp2 : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ a p.2 * b (p.1 - p.2) ^ 2 :=
    (Equiv.prodComm _ _).summable_iff.mpr hp1
  obtain ⟨hrow, hcol⟩ := (summable_prod_of_nonneg fun _ ↦ mul_nonneg (ha0 _) (sq_nonneg _)).mp hp2
  have htot : ∑' n, ∑' n₁, a n₁ * b (n - n₁) ^ 2 = (∑' n₁, a n₁) * B := by
    rw [← hp2.tsum_prod' hrow]
    exact ((Equiv.prodComm _ _).tsum_eq F).trans
      (by rw [hp1.tsum_prod' h1]; simp_rw [F, h1s, tsum_mul_right])
  have hcs n := summable_mul_and_tsum_le_of_sq (fun _ ↦ Real.sqrt_nonneg _)
    (fun n₁ ↦ mul_nonneg (Real.sqrt_nonneg _) (hb0 (n - n₁))) (ha.congr fun n₁ ↦
    (Real.sq_sqrt (ha0 n₁)).symm) ((hrow n).congr fun n₁ ↦ by rw [mul_pow, Real.sq_sqrt (ha0 n₁)])
  simp_rw [← mul_assoc, Real.mul_self_sqrt (ha0 _), mul_pow, Real.sq_sqrt (ha0 _)] at hcs
  have hc := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (hcs n).2) (hcol.mul_left _)
  exact ⟨fun n ↦ (hcs n).1, hc, (hc.tsum_le_tsum (fun n ↦ (hcs n).2)
    (hcol.mul_left _)).trans_eq (by rw [tsum_mul_left, htot]; ring)⟩

/-- Summability of $|n|^{-2r}$ on $\mathbb{Z}^d \setminus \{0\}$ for $r > d / 2$. -/
theorem summable_ite_freqSq_rpow_neg {r : ℝ} (hr : (d : ℝ) / 2 < r) :
    Summable fun n : Fin d → ℤ ↦ if n = 0 then (0 : ℝ) else (freqSq n : ℝ) ^ (-r) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    (TauCeti.summable_pi_int_norm_rpow (-2 * r) (by simpa using by linarith))
  by_cases hn : n = 0; · subst hn; simp only [↓reduceIte]; positivity
  simpa [hn] using (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hn))
    (norm_pi_sq_le_freqSq n) (by linarith [Nat.cast_nonneg (α := ℝ) d])).trans_eq
    (by rw [← Real.rpow_natCast ‖n‖ 2, ← Real.rpow_mul (norm_nonneg n)]; ring_nf)
private def freqWeightSum (d : ℕ) (s : ℝ) : ℝ :=
  ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else (freqSq n : ℝ) ^ (-s)
private theorem summable_and_tsum_sq_le_of_weighted_l2 (hs : (d : ℝ) / 2 < s)
    {c : (Fin d → ℤ) → ℝ} (hc0 : c 0 = 0) (hcnn : ∀ n, 0 ≤ c n)
    (hsum : Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * c n ^ 2) :
    Summable c ∧ (∑' n, c n) ^ 2 ≤ freqWeightSum d s * ∑' n, (freqSq n : ℝ) ^ s * c n ^ 2 := by
  let a (n : Fin d → ℤ) : ℝ := if n = 0 then 0 else (freqSq n : ℝ) ^ (-s / 2)
  let b (n : Fin d → ℤ) : ℝ := (freqSq n : ℝ) ^ (s / 2) * c n
  have ha : (fun n ↦ a n ^ 2) = fun n ↦ if n = 0 then 0 else (freqSq n : ℝ) ^ (-s) :=
    funext fun n ↦ by by_cases hn : n = 0 <;> simp [a, hn, rpow_half_sq (Nat.cast_nonneg _) (-s)]
  have hb : (fun n ↦ b n ^ 2) = fun n ↦ (freqSq n : ℝ) ^ s * c n ^ 2 := funext fun n ↦ by
    by_cases hn : n = 0 <;> simp [b, hn, hc0, mul_pow, rpow_half_sq (Nat.cast_nonneg _) s]
  have heq : (fun n ↦ a n * b n) = c := funext fun n ↦ by
    by_cases hn : n = 0; · simp [a, hn, hc0]
    simp [a, b, hn, ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)),
      neg_div]
  have hcs := summable_mul_and_tsum_le_of_sq (fun n ↦ by dsimp [a]; split_ifs <;> positivity)
    (fun n ↦ mul_nonneg (by positivity) (hcnn n)) (ha ▸ summable_ite_freqSq_rpow_neg hs) (hb ▸ hsum)
  rwa [heq, ha, hb] at hcs

/-- Summability of $\sum_n \|\hat{u}(n)\|$ for $u \in \dot{H}^s(\mathbb{T}^d)$, $s > d / 2$. -/
theorem summable_norm_fourierCoeff (hs : (d : ℝ) / 2 < s) (u : Hdot d s) :
    Summable fun n : Fin d → ℤ ↦ ‖Hdot.fourierCoeff u n‖ :=
  (summable_and_tsum_sq_le_of_weighted_l2 hs (by simp) (fun _ ↦ norm_nonneg _)
    (Hdot.summable_fourierCoeff u)).1

/-- Sobolev $\ell^1$ embedding $\|\hat{u}\|_{\ell^1} \le C \|u\|_{\dot{H}^s}$ for $s > d / 2$. -/
theorem tsum_norm_fourierCoeff_le (hs : (d : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hdot d s, (∑' n : Fin d → ℤ, ‖Hdot.fourierCoeff u n‖) ≤ C * ‖u‖ := by
  refine ⟨Real.sqrt (freqWeightSum d s) + 1, by positivity, fun u ↦ ?_⟩
  have hle := (summable_and_tsum_sq_le_of_weighted_l2 hs (by simp) (fun _ ↦ norm_nonneg _)
    (Hdot.summable_fourierCoeff u)).2
  rw [← Hdot.norm_sq_eq_tsum u] at hle
  have hw0 : 0 ≤ freqWeightSum d s := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have h1 := Real.le_sqrt_of_sq_le (hle.trans_eq (by rw [← Real.sq_sqrt hw0, ← mul_pow]))
  rw [Real.sqrt_sq (by positivity)] at h1; linarith [norm_nonneg u]
private theorem freqSq_add_rpow_half_le (hs : 0 ≤ s) (n n₁ : Fin d → ℤ) :
    (freqSq n : ℝ) ^ (s / 2) ≤
      2 ^ s * ((freqSq n₁ : ℝ) ^ (s / 2) + (freqSq (n - n₁) : ℝ) ^ (s / 2)) := by
  have hfn (m : Fin d → ℤ) : ‖freqCVec m‖ ^ s = (freqSq m : ℝ) ^ (s / 2) := by
    rw [norm_freqCVec, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_eq_div]
  have htri : ‖freqCVec n‖ ≤ 2 * max ‖freqCVec n₁‖ ‖freqCVec (n - n₁)‖ := by
    have := (show freqCVec n = freqCVec n₁ + freqCVec (n - n₁) by
      rw [← freqCVec_add, add_sub_cancel]) ▸ norm_add_le _ _
    linarith [le_max_left ‖freqCVec n₁‖ ‖freqCVec (n - n₁)‖,
      le_max_right ‖freqCVec n₁‖ ‖freqCVec (n - n₁)‖]
  rw [← hfn n]; refine ((Real.rpow_le_rpow (norm_nonneg _) htri hs).trans_eq (Real.mul_rpow
    (by norm_num) (le_max_of_le_left (norm_nonneg _)))).trans (mul_le_mul_of_nonneg_left
    ?_ (by positivity))
  rcases max_choice ‖freqCVec n₁‖ ‖freqCVec (n - n₁)‖ with h | h <;> rw [h, hfn] <;>
    [exact le_add_of_nonneg_right (by positivity); exact le_add_of_nonneg_left (by positivity)]
private theorem conv_hdot_energy_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hs : (d : ℝ) / 2 < s) (Φ : (Fin d → ℤ) → (Fin d → ℤ) → E) {a₁ a₂ : (Fin d → ℤ) → ℝ}
    (ha₁0 : ∀ m, 0 ≤ a₁ m) (ha₂0 : ∀ m, 0 ≤ a₂ m) (ha₁z : a₁ 0 = 0) (ha₂z : a₂ 0 = 0)
    (hb₁ : Summable fun m ↦ (freqSq m : ℝ) ^ s * a₁ m ^ 2)
    (hb₂ : Summable fun m ↦ (freqSq m : ℝ) ^ s * a₂ m ^ 2)
    (hΦ : ∀ n₁ n₂, ‖Φ n₁ n₂‖ ≤ a₁ n₁ * a₂ n₂) : (∀ n, Summable fun n₁ ↦ Φ n₁ (n - n₁)) ∧
    (Summable fun n ↦
      (freqSq n : ℝ) ^ s * ‖if n = 0 then (0 : E) else ∑' n₁, Φ n₁ (n - n₁)‖ ^ 2) ∧
    ∑' n, (freqSq n : ℝ) ^ s * ‖if n = 0 then (0 : E) else ∑' n₁, Φ n₁ (n - n₁)‖ ^ 2 ≤
      (2 ^ (s + 1) * Real.sqrt (freqWeightSum d s)) ^ 2 *
        ((∑' m, (freqSq m : ℝ) ^ s * a₁ m ^ 2) * ∑' m, (freqSq m : ℝ) ^ s * a₂ m ^ 2) := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  obtain ⟨ha₁, h1⟩ := summable_and_tsum_sq_le_of_weighted_l2 hs ha₁z ha₁0 hb₁
  obtain ⟨ha₂, h2⟩ := summable_and_tsum_sq_le_of_weighted_l2 hs ha₂z ha₂0 hb₂
  let b₁ m := (freqSq m : ℝ) ^ (s / 2) * a₁ m; let b₂ m := (freqSq m : ℝ) ^ (s / 2) * a₂ m
  let S₁ n := ∑' n₁, a₂ n₁ * b₁ (n - n₁); let S₂ n := ∑' n₁, a₁ n₁ * b₂ (n - n₁)
  have hsq (a : (Fin d → ℤ) → ℝ) : (fun m ↦ ((freqSq m : ℝ) ^ (s / 2) * a m) ^ 2) =
      fun m ↦ (freqSq m : ℝ) ^ s * a m ^ 2 :=
    funext fun m ↦ by rw [mul_pow, rpow_half_sq (Nat.cast_nonneg _) s]
  have hc1 :=
    tsum_sq_conv_le ha₂0 (fun m ↦ mul_nonneg (by positivity) (ha₁0 m)) ha₂ (hsq a₁ ▸ hb₁)
  have hc2 :=
    tsum_sq_conv_le ha₁0 (fun m ↦ mul_nonneg (by positivity) (ha₂0 m)) ha₁ (hsq a₂ ▸ hb₂)
  have hsn n : Summable fun n₁ ↦ ‖Φ n₁ (n - n₁)‖ := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n₁ ↦ (hΦ n₁ (n - n₁)).trans (mul_le_mul_of_nonneg_left
      (ha₂.le_tsum (n - n₁) fun _ _ ↦ ha₂0 _) (ha₁0 n₁))) (ha₁.mul_right _)
  have hbd n : (freqSq n : ℝ) ^ s * ‖if n = 0 then (0 : E) else ∑' n₁, Φ n₁ (n - n₁)‖ ^ 2 ≤
      2 * (2 ^ s) ^ 2 * (S₁ n ^ 2 + S₂ n ^ 2) := by
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    have hsub1 : Summable fun n₁ ↦ b₁ n₁ * a₂ (n - n₁) := ((Equiv.subLeft n).summable_iff
      (f := fun m ↦ b₁ m * a₂ (n - m))).mp ((hc1.1 n).congr fun m ↦ by simp [b₁, mul_comm])
    have hrew : S₁ n = ∑' n₁, b₁ n₁ * a₂ (n - n₁) := ((Equiv.subLeft n).tsum_eq
      fun m ↦ a₂ m * b₁ (n - m)).symm.trans (tsum_congr fun _ ↦ by simp [mul_comm])
    have hw : (freqSq n : ℝ) ^ (s / 2) * ‖∑' n₁, Φ n₁ (n - n₁)‖ ≤ 2 ^ s * (S₁ n + S₂ n) := by
      rw [hrew, show S₂ n = ∑' n₁, a₁ n₁ * b₂ (n - n₁) from rfl, ← hsub1.tsum_add (hc2.1 n),
        ← tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hsn n)) (by positivity)).trans ?_
      rw [← tsum_mul_left]; exact Summable.tsum_le_tsum (fun n₁ ↦ ((mul_le_mul_of_nonneg_left
        (hΦ n₁ (n - n₁)) (by positivity)).trans (mul_le_mul_of_nonneg_right
        (freqSq_add_rpow_half_le hs0 n n₁) (mul_nonneg (ha₁0 _) (ha₂0 _)))).trans_eq
        (by simp only [b₁]; ring)) ((hsn n).mul_left _) ((hsub1.add (hc2.1 n)).mul_left _)
    simpa [hn, mul_pow, rpow_half_sq (Nat.cast_nonneg _) s, mul_comm (2 : ℝ) ((2 ^ s) ^ 2),
      mul_assoc] using (pow_le_pow_left₀ (by positivity) hw 2).trans (by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (S₁ n - S₂ n)])
          (by positivity))
  have hsr := (hc1.2.1.add hc2.2.1).mul_left (2 * (2 ^ s) ^ 2)
  have hsl := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd hsr
  refine ⟨fun n ↦ (hsn n).of_norm, hsl, (hsl.tsum_le_tsum hbd hsr).trans ?_⟩
  have hw0 : 0 ≤ freqWeightSum d s := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have ht1 : 0 ≤ ∑' m, (freqSq m : ℝ) ^ s * a₁ m ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have ht2 : 0 ≤ ∑' m, (freqSq m : ℝ) ^ s * a₂ m ^ 2 := tsum_nonneg fun _ ↦ by positivity
  rw [tsum_mul_left, hc1.2.1.tsum_add hc2.2.1, Real.rpow_add_one (by norm_num) s, mul_pow,
    Real.sq_sqrt hw0]
  have hadd := add_le_add hc1.2.2 hc2.2.2; rw [hsq a₁, hsq a₂] at hadd
  nlinarith [mul_le_mul_of_nonneg_right h1 ht2, mul_le_mul_of_nonneg_right h2 ht1]
private theorem exists_bilinear_bound {α β γ : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] [SeminormedAddCommGroup γ] {F : α → β → γ} (K : ℝ) (hK : 0 ≤ K)
    (hsq : ∀ u v, ‖F u v‖ ^ 2 ≤ K ^ 2 * (‖u‖ * ‖v‖) ^ 2) :
    ∃ C > 0, ∀ u v, ‖F u v‖ ≤ C * ‖u‖ * ‖v‖ := ⟨K + 1, by positivity, fun u v ↦ by
  have : ‖F u v‖ ^ 2 ≤ ((K + 1) * (‖u‖ * ‖v‖)) ^ 2 := by
    nlinarith [hsq u v, mul_nonneg hK (sq_nonneg (‖u‖ * ‖v‖)), sq_nonneg (‖u‖ * ‖v‖)]
  nlinarith [norm_nonneg (F u v), show 0 ≤ (K + 1) * (‖u‖ * ‖v‖) by positivity]⟩

/-! ### 2. Outer Product `outerHdot`, Sobolev Algebra Bound, and $\Lambda(j)$ Support -/

/-- Tensor outer product $x \otimes y \in (\mathbb{C}^d)^{\otimes 2}$. -/
def outerCMat (x y : CVec d) : CMat d := WithLp.toLp 2 fun p : Fin d × Fin d ↦ x p.1 * y p.2
theorem outerCMat_def (x y : CVec d) :
    outerCMat x y = WithLp.toLp 2 fun p : Fin d × Fin d ↦ x p.1 * y p.2 := by rfl
@[simp] theorem outerCMat_apply (x y : CVec d) (p : Fin d × Fin d) :
    outerCMat x y p = x p.1 * y p.2 := by rfl
@[simp] theorem outerCMat_zero_left (y : CVec d) : outerCMat 0 y = 0 := by ext p; simp
@[simp] theorem outerCMat_zero_right (x : CVec d) : outerCMat x 0 = 0 := by ext p; simp
theorem outerCMat_add_left (x₁ x₂ y : CVec d) :
    outerCMat (x₁ + x₂) y = outerCMat x₁ y + outerCMat x₂ y := by ext p; simp [add_mul]
theorem outerCMat_add_right (x y₁ y₂ : CVec d) :
    outerCMat x (y₁ + y₂) = outerCMat x y₁ + outerCMat x y₂ := by ext p; simp [mul_add]
theorem outerCMat_smul_left (r : ℝ) (x y : CVec d) :
    outerCMat (r • x) y = r • outerCMat x y := by ext p; simp [Complex.real_smul]; ring
theorem outerCMat_smul_right (r : ℝ) (x y : CVec d) :
    outerCMat x (r • y) = r • outerCMat x y := by ext p; simp [Complex.real_smul]; ring
@[simp] theorem cmatConj_outerCMat (x y : CVec d) :
    cmatConj (outerCMat x y) = outerCMat (cvecConj x) (cvecConj y) := by ext p; simp

/-- Hilbert–Schmidt norm identity $\|x \otimes y\| = \|x\| \|y\|$. -/
theorem norm_outerCMat_eq (x y : CVec d) : ‖outerCMat x y‖ = ‖x‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  simp_rw [EuclideanSpace.norm_eq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]

private def cvecConjCLM (d : ℕ) : CVec d →L[ℝ] CVec d := LinearMap.mkContinuous
  { toFun := cvecConj, map_add' := cvecConj_add, map_smul' := cvecConj_real_smul } 1 (by simp)
private def cmatConjCLM (d : ℕ) : CMat d →L[ℝ] CMat d := LinearMap.mkContinuous
  { toFun := cmatConj, map_add' := cmatConj_add, map_smul' := cmatConj_real_smul } 1 (by simp)
private theorem outerHdot_mode_data (hs : (d : ℝ) / 2 < s) (u v : Hdot d s) :
    (∀ n, Summable fun n₁ ↦ outerCMat (u.fourierCoeff n₁) (v.fourierCoeff (n - n₁))) ∧
    (Summable fun n ↦ (freqSq n : ℝ) ^ s * ‖if n = 0 then 0 else
      ∑' n₁, outerCMat (u.fourierCoeff n₁) (v.fourierCoeff (n - n₁))‖ ^ 2) ∧
    (∑' n, (freqSq n : ℝ) ^ s * ‖if n = 0 then 0 else
      ∑' n₁, outerCMat (u.fourierCoeff n₁) (v.fourierCoeff (n - n₁))‖ ^ 2 ≤
      (2 ^ (s + 1) * Real.sqrt (freqWeightSum d s)) ^ 2 * (‖u‖ * ‖v‖) ^ 2) := by
  have h := conv_hdot_energy_le hs (fun n₁ n₂ ↦ outerCMat (u.fourierCoeff n₁) (v.fourierCoeff n₂))
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (by simp) (by simp)
    (Hdot.summable_fourierCoeff u) (Hdot.summable_fourierCoeff v) fun _ _ ↦
      (norm_outerCMat_eq _ _).le
  rwa [← Hdot.norm_sq_eq_tsum u, ← Hdot.norm_sq_eq_tsum v, ← mul_pow] at h

/-- Mean-zero Sobolev outer product $u \otimes v - \int u \otimes v \in \dot{H}^s$. -/
def outerHdot (hs : (d : ℝ) / 2 < s) (u v : Hdot d s) : HdotMat d s :=
  HdotMat.ofFourierModes (fun n ↦ if n = 0 then 0 else ∑' n₁ : Fin d → ℤ,
      outerCMat (Hdot.fourierCoeff u n₁) (Hdot.fourierCoeff v (n - n₁))) (by simp) (fun n ↦ by
    by_cases hn : n = 0; · subst hn; simp
    simp only [hn, neg_ne_zero.mpr hn, ↓reduceIte]
    rw [show cmatConj _ = cmatConjCLM d _ from rfl, (cmatConjCLM d).map_tsum
      ((outerHdot_mode_data hs u v).1 n), ← (Equiv.neg (Fin d → ℤ)).tsum_eq fun n₁ ↦
        outerCMat (u.fourierCoeff n₁) (v.fourierCoeff (-n - n₁))]
    exact tsum_congr fun n₁ ↦ by
      change cmatConj (outerCMat _ _) = _
      simp [Hdot.cvecConj_fourierCoeff, show -(n - n₁) = -n - -n₁ by abel])
    (outerHdot_mode_data hs u v).2.1
@[simp] theorem fourierCoeff_outerHdot (hs : (d : ℝ) / 2 < s) (u v : Hdot d s) (n : Fin d → ℤ) :
    HdotMat.fourierCoeff (outerHdot hs u v) n = if n = 0 then 0 else
      ∑' n₁ : Fin d → ℤ, outerCMat (Hdot.fourierCoeff u n₁) (Hdot.fourierCoeff v (n - n₁)) := by
  rw [outerHdot]; exact HdotMat.fourierCoeff_ofFourierModes _ _ _ _ n
private theorem outerHdot_ext (hs : (d : ℝ) / 2 < s) {u v : Hdot d s} {w : HdotMat d s}
    (hw : ∀ n ≠ 0, w.fourierCoeff n =
      ∑' n₁, outerCMat (u.fourierCoeff n₁) (v.fourierCoeff (n - n₁))) : outerHdot hs u v = w :=
  HdotMat.ext_fourierCoeff fun n ↦ by by_cases hn : n = 0 <;> simp [hn, hw]
theorem outerHdot_add_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ v : Hdot d s) :
    outerHdot hs (u₁ + u₂) v = outerHdot hs u₁ v + outerHdot hs u₂ v :=
  outerHdot_ext hs fun n hn ↦ by simpa [hn, outerCMat_add_left] using
    (((outerHdot_mode_data hs u₁ v).1 n).tsum_add ((outerHdot_mode_data hs u₂ v).1 n)).symm
theorem outerHdot_add_right (hs : (d : ℝ) / 2 < s) (u v₁ v₂ : Hdot d s) :
    outerHdot hs u (v₁ + v₂) = outerHdot hs u v₁ + outerHdot hs u v₂ :=
  outerHdot_ext hs fun n hn ↦ by simpa [hn, outerCMat_add_right] using
    (((outerHdot_mode_data hs u v₁).1 n).tsum_add ((outerHdot_mode_data hs u v₂).1 n)).symm
theorem outerHdot_smul_left (hs : (d : ℝ) / 2 < s) (r : ℝ) (u v : Hdot d s) :
    outerHdot hs (r • u) v = r • outerHdot hs u v := outerHdot_ext hs fun n hn ↦ by
  simpa [hn, outerCMat_smul_left] using
    ((outerHdot_mode_data hs u v).1 n).tsum_const_smul r |>.symm
theorem outerHdot_smul_right (hs : (d : ℝ) / 2 < s) (r : ℝ) (u v : Hdot d s) :
    outerHdot hs u (r • v) = r • outerHdot hs u v := outerHdot_ext hs fun n hn ↦ by
  simpa [hn, outerCMat_smul_right] using
    ((outerHdot_mode_data hs u v).1 n).tsum_const_smul r |>.symm
theorem outerHdot_sub_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ v : Hdot d s) :
    outerHdot hs (u₁ - u₂) v = outerHdot hs u₁ v - outerHdot hs u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u₂, outerHdot_add_left, outerHdot_smul_left]
  simp [sub_eq_add_neg]
theorem outerHdot_sub_right (hs : (d : ℝ) / 2 < s) (u v₁ v₂ : Hdot d s) :
    outerHdot hs u (v₁ - v₂) = outerHdot hs u v₁ - outerHdot hs u v₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v₂, outerHdot_add_right, outerHdot_smul_right]
  simp [sub_eq_add_neg]
@[simp] theorem outerHdot_zero_left (hs : (d : ℝ) / 2 < s) (v : Hdot d s) :
    outerHdot hs 0 v = 0 := by ext n; simp
@[simp] theorem outerHdot_zero_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) :
    outerHdot hs u 0 = 0 := by ext n; simp

/-- Sobolev algebra bound $\|u \otimes v - \int u \otimes v\|_{\dot{H}^s} \le C \|u\| \|v\|$. -/
theorem norm_outerHdot_le (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ u v : Hdot d s, ‖outerHdot hs u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  exists_bilinear_bound (2 ^ (s + 1) * Real.sqrt (freqWeightSum d s)) (by positivity) fun u v ↦ by
    rw [HdotMat.norm_sq_eq_tsum]; simp_rw [fourierCoeff_outerHdot]
    exact (outerHdot_mode_data hs u v).2.2
theorem embed_outerHdot {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (hs₁ : (d : ℝ) / 2 < s₁) (u v : Hdot d s₂) :
    HdotMat.embed h (outerHdot (lt_of_lt_of_le hs₁ h) u v) =
      outerHdot hs₁ (Hdot.embed h u) (Hdot.embed h v) := by ext n; simp
private theorem hasSum_mFourierCoeff_mul {a b : Torus d → ℝ} (ha : Continuous a)
    (hb : Continuous b) (n : Fin d → ℤ) : HasSum (fun n₁ : Fin d → ℤ ↦
      mFourierCoeff (fun z ↦ (a z : ℂ)) n₁ * mFourierCoeff (fun z ↦ (b z : ℂ)) (n - n₁))
      (mFourierCoeff (fun z ↦ (a z * b z : ℂ)) n) := by
  let μ : Measure (Torus d) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let fa : C(Torus d, ℂ) := ⟨fun z ↦ (a z : ℂ), Complex.continuous_ofReal.comp ha⟩
  let fb : C(Torus d, ℂ) := ⟨fun z ↦ mFourier (-n) z * (b z : ℂ),
    (mFourier _).continuous.mul (Complex.continuous_ofReal.comp hb)⟩
  let lfa := ContinuousMap.toLp 2 μ ℂ fa; let lfb := ContinuousMap.toLp 2 μ ℂ fb
  have hae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ fa
  have hbe := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ fb
  have h := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr
    (UnitAddTorus.hasSum_prod_mFourierCoeff lfa lfb)
  change HasSum _ (∫ t : Torus d, conj (lfa t) * lfb t ∂μ) at h
  rw [show (∫ t : Torus d, conj (lfa t) * lfb t ∂μ) =
    mFourierCoeff (fun z ↦ (a z * b z : ℂ)) n from integral_congr_ae (by
      filter_upwards [hae, hbe] with z h1 h2; rw [h1, h2]; simp [fa, fb, smul_eq_mul]; ring)] at h
  refine h.congr_fun fun n₁ ↦ ?_; dsimp; congr 1
  · rw [eq_comm]; change conj (∫ z : Torus d, mFourier (- -n₁) z • lfa z ∂μ) = _
    rw [← integral_conj]; exact integral_congr_ae (by
      filter_upwards [hae] with z hz; rw [hz]; simp [fa, smul_eq_mul, ← mFourier_neg])
  · rw [eq_comm]; exact integral_congr_ae (by
      filter_upwards [hbe] with z hz; rw [hz]
      simp [fb, smul_eq_mul, ← mul_assoc, ← mFourier_add, show n₁ + -n = -(n - n₁) by abel])

/-- Compatibility of `outerHdot` with `torusOuter` at every nonzero Fourier frequency. -/
theorem fourierCoeff_outerHdot_ofSmooth (hs : (d : ℝ) / 2 < s) {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0) (hg : IsSmoothVec g)
    (hg0 : vecFourierCoeff g 0 = 0) {n : Fin d → ℤ} (hn : n ≠ 0) :
    HdotMat.fourierCoeff (outerHdot hs (Hdot.ofSmooth s f hf hf0)
      (Hdot.ofSmooth s g hg hg0)) n = matFourierCoeff (torusOuter f g) n := by
  ext p
  rw [fourierCoeff_outerHdot, ite_eq_right_iff.mpr fun h ↦ absurd h hn, matFourierCoeff_apply]
  have hsum := (outerHdot_mode_data hs (Hdot.ofSmooth s f hf hf0) (Hdot.ofSmooth s g hg hg0)).1 n
  let pr : StrongDual ℂ (CMat d) := EuclideanSpace.proj p
  rw [show (∑' n₁, outerCMat _ _) p = pr _ from rfl, pr.map_tsum hsum]
  simpa [pr, torusOuter_apply] using (hasSum_mFourierCoeff_mul ((isSmoothVec_def f).mp hf
    p.1).continuous ((isSmoothVec_def g).mp hg p.2).continuous n).tsum_eq
private theorem not_mem_lambdaSet_of_le {k ℓ j₁ j₂ : ℕ} (hle : j₁ ≤ j₂)
    (h : (k, ℓ) ∉ lambdaSet j₁) : (k, ℓ) ∉ lambdaSet j₂ := fun h2 ↦
  h (mem_lambdaSet_iff.mpr (le_trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle))
    (mem_lambdaSet_iff.mp h2)))

/-- Lemma 2.4 (ii) on `HdotMat`. -/
theorem projShellMat_outerHdot_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ j : ℕ}
    (h : (k, ℓ) ∉ lambdaSet j) (f g : Hdot d s) :
    projShellMat j (outerHdot hs (projShell k f) (projShell ℓ g)) = 0 :=
  HdotMat.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_projShellMat, HdotMat.fourierCoeff_zero_elem, fourierCoeff_outerHdot]
    split_ifs with hj hn <;> try rfl
    refine (tsum_congr fun n₁ ↦ ?_).trans tsum_zero
    simp only [fourierCoeff_projShell]; split_ifs with hk hℓ
    · exact absurd (mem_freqShell_iff.mpr (by simpa [add_sub_cancel] using hj))
        (not_mem_lambdaSet_disjoint_sum h (mem_freqShell_iff.mpr hk) (mem_freqShell_iff.mpr hℓ))
    all_goals simp
theorem projGtMat_outerHdot_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ J : ℕ}
    (h : (k, ℓ) ∉ lambdaSet (J + 1)) (f g : Hdot d s) :
    projGtMat J (outerHdot hs (projShell k f) (projShell ℓ g)) = 0 :=
  HdotMat.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_projGtMat, HdotMat.fourierCoeff_zero_elem]; split_ifs with hJ <;> try rfl
    simpa [fourierCoeff_projShellMat] using congrArg (HdotMat.fourierCoeff · n)
      (projShellMat_outerHdot_projShell_eq_zero hs (not_mem_lambdaSet_of_le hJ h) f g)

/-! ### 3. Advection `advectHdot`, Navier–Stokes Bilinear Term `nseB`, and Identities -/

private theorem advectHdot_mode_data (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1)) :
    (∀ n, Summable fun n₁ ↦
      (I * cvecDot (u.fourierCoeff n₁) (freqCVec (n - n₁))) • v.fourierCoeff (n - n₁)) ∧
    (Summable fun n ↦ (freqSq n : ℝ) ^ s * ‖if n = 0 then 0 else ∑' n₁,
      (I * cvecDot (u.fourierCoeff n₁) (freqCVec (n - n₁))) • v.fourierCoeff (n - n₁)‖ ^ 2) ∧
    (∑' n, (freqSq n : ℝ) ^ s * ‖if n = 0 then 0 else ∑' n₁,
      (I * cvecDot (u.fourierCoeff n₁) (freqCVec (n - n₁))) • v.fourierCoeff (n - n₁)‖ ^ 2 ≤
      (2 ^ (s + 1) * Real.sqrt (freqWeightSum d s)) ^ 2 * (‖u‖ * ‖v‖) ^ 2) := by
  let a₂ m := (freqSq m : ℝ) ^ (1 / 2 : ℝ) * ‖v.fourierCoeff m‖
  have hrew (m : Fin d → ℤ) :
      (freqSq m : ℝ) ^ s * a₂ m ^ 2 = (freqSq m : ℝ) ^ (s + 1) * ‖v.fourierCoeff m‖ ^ 2 := by
    rw [mul_pow, rpow_half_sq (Nat.cast_nonneg _) 1, ← mul_assoc,
      Real.rpow_add' (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ d / 2 by positivity])]
  have hbd n₁ n₂ : ‖(I * cvecDot (u.fourierCoeff n₁) (freqCVec n₂)) • v.fourierCoeff n₂‖ ≤
      ‖u.fourierCoeff n₁‖ * a₂ n₂ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
    refine (mul_le_mul_of_nonneg_right (norm_cvecDot_le _ _) (norm_nonneg _)).trans_eq ?_
    rw [norm_freqCVec, Real.sqrt_eq_rpow]; simp [a₂, mul_assoc]
  have h := conv_hdot_energy_le hs (fun n₁ n₂ ↦ (I * cvecDot (u.fourierCoeff n₁)
    (freqCVec n₂)) • v.fourierCoeff n₂) (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    (by simp) (by simp [a₂]) (Hdot.summable_fourierCoeff u)
    ((Hdot.summable_fourierCoeff v).congr fun m ↦ (hrew m).symm) hbd
  simp_rw [hrew] at h
  rwa [← Hdot.norm_sq_eq_tsum u, ← Hdot.norm_sq_eq_tsum v, ← mul_pow] at h

/-- Mean-zero Sobolev advection $(u \cdot \nabla) v - \int (u \cdot \nabla) v \in \dot{H}^s$. -/
def advectHdot (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1)) : Hdot d s :=
  Hdot.ofFourierModes (fun n ↦ if n = 0 then 0 else ∑' n₁ : Fin d → ℤ,
      (I * cvecDot (Hdot.fourierCoeff u n₁) (freqCVec (n - n₁))) • Hdot.fourierCoeff v (n - n₁))
    (by simp) (fun n ↦ by
      by_cases hn : n = 0; · subst hn; simp
      simp only [hn, neg_ne_zero.mpr hn, ↓reduceIte]
      rw [show cvecConj _ = cvecConjCLM d _ from rfl, (cvecConjCLM d).map_tsum
        ((advectHdot_mode_data hs u v).1 n), ← (Equiv.neg (Fin d → ℤ)).tsum_eq fun n₁ ↦
          (I * cvecDot (u.fourierCoeff n₁) (freqCVec (-n - n₁))) • v.fourierCoeff (-n - n₁)]
      refine tsum_congr fun n₁ ↦ ?_; change cvecConj ((I * cvecDot _ _) • _) = _
      rw [cvecConj_smul, map_mul, conj_I, conj_cvecDot, cvecConj_freqCVec,
        Hdot.cvecConj_fourierCoeff, Hdot.cvecConj_fourierCoeff, Equiv.neg_apply,
        show (-n - -n₁ : Fin d → ℤ) = -(n - n₁) by abel, freqCVec_neg, cvecDot_neg_right,
        show -(n - n₁) = -n - -n₁ by abel]; congr 1; ring)
    (advectHdot_mode_data hs u v).2.1
@[simp] theorem fourierCoeff_advectHdot (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1))
    (n : Fin d → ℤ) : Hdot.fourierCoeff (advectHdot hs u v) n = if n = 0 then 0 else
      ∑' n₁ : Fin d → ℤ, (I * cvecDot (Hdot.fourierCoeff u n₁) (freqCVec n - freqCVec n₁)) •
        Hdot.fourierCoeff v (n - n₁) := by rw [advectHdot]; simp [freqCVec_sub]
theorem fourierCoeff_advectHdot_eq (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1))
    {n : Fin d → ℤ} (hn : n ≠ 0) : Hdot.fourierCoeff (advectHdot hs u v) n = ∑' n₁ : Fin d → ℤ,
      (I * cvecDot (Hdot.fourierCoeff u n₁) (freqCVec (n - n₁))) •
        Hdot.fourierCoeff v (n - n₁) := by simp [hn]
private theorem advectHdot_ext (hs : (d : ℝ) / 2 < s) {u : Hdot d s} {v : Hdot d (s + 1)}
    {w : Hdot d s} (hw : ∀ n ≠ 0, w.fourierCoeff n = ∑' n₁,
      (I * cvecDot (u.fourierCoeff n₁) (freqCVec (n - n₁))) • v.fourierCoeff (n - n₁)) :
    advectHdot hs u v = w :=
  Hdot.ext_fourierCoeff fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn, fourierCoeff_advectHdot_eq hs, hw]
theorem advectHdot_add_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ : Hdot d s) (v : Hdot d (s + 1)) :
    advectHdot hs (u₁ + u₂) v = advectHdot hs u₁ v + advectHdot hs u₂ v :=
  advectHdot_ext hs fun n hn ↦ by
    simpa [Hdot.fourierCoeff_add, fourierCoeff_advectHdot_eq hs _ _ hn, cvecDot_add_left,
      mul_add, add_smul] using
      (((advectHdot_mode_data hs u₁ v).1 n).tsum_add ((advectHdot_mode_data hs u₂ v).1 n)).symm
theorem advectHdot_add_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v₁ v₂ : Hdot d (s + 1)) :
    advectHdot hs u (v₁ + v₂) = advectHdot hs u v₁ + advectHdot hs u v₂ :=
  advectHdot_ext hs fun n hn ↦ by
    simpa [Hdot.fourierCoeff_add, fourierCoeff_advectHdot_eq hs _ _ hn, smul_add] using
      (((advectHdot_mode_data hs u v₁).1 n).tsum_add ((advectHdot_mode_data hs u v₂).1 n)).symm
theorem advectHdot_smul_left (hs : (d : ℝ) / 2 < s) (r : ℝ) (u : Hdot d s) (v : Hdot d (s + 1)) :
    advectHdot hs (r • u) v = r • advectHdot hs u v :=
  advectHdot_ext hs fun n hn ↦ by
    rw [Hdot.fourierCoeff_smul, fourierCoeff_advectHdot_eq hs _ _ hn,
      ← ((advectHdot_mode_data hs u v).1 n).tsum_const_smul r]
    refine tsum_congr fun n₁ ↦ ?_; ext i; simp [cvecDot_def, Complex.real_smul, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_left_comm]
theorem advectHdot_smul_right (hs : (d : ℝ) / 2 < s) (r : ℝ) (u : Hdot d s) (v : Hdot d (s + 1)) :
    advectHdot hs u (r • v) = r • advectHdot hs u v :=
  advectHdot_ext hs fun n hn ↦ by
    simpa [Hdot.fourierCoeff_smul, fourierCoeff_advectHdot_eq hs _ _ hn,
      smul_comm _ r (v.fourierCoeff _)] using
      ((advectHdot_mode_data hs u v).1 n).tsum_const_smul r |>.symm
theorem advectHdot_sub_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ : Hdot d s) (v : Hdot d (s + 1)) :
    advectHdot hs (u₁ - u₂) v = advectHdot hs u₁ v - advectHdot hs u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u₂, advectHdot_add_left, advectHdot_smul_left]
  simp [sub_eq_add_neg]
theorem advectHdot_sub_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v₁ v₂ : Hdot d (s + 1)) :
    advectHdot hs u (v₁ - v₂) = advectHdot hs u v₁ - advectHdot hs u v₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v₂, advectHdot_add_right, advectHdot_smul_right]
  simp [sub_eq_add_neg]
@[simp] theorem advectHdot_zero_left (hs : (d : ℝ) / 2 < s) (v : Hdot d (s + 1)) :
    advectHdot hs 0 v = 0 := by ext n; simp
@[simp] theorem advectHdot_zero_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) :
    advectHdot hs u 0 = 0 := by ext n; simp

/-- Bilinear Sobolev estimate $\|(u \cdot \nabla) v\|_{\dot{H}^s} \le C \|u\| \|v\|$. -/
theorem norm_advectHdot_le (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖advectHdot hs u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  exists_bilinear_bound (2 ^ (s + 1) * Real.sqrt (freqWeightSum d s)) (by positivity) fun u v ↦ by
    rw [Hdot.norm_sq_eq_tsum]; simp_rw [fourierCoeff_advectHdot, ← freqCVec_sub]
    exact (advectHdot_mode_data hs u v).2.2

/-- Navier–Stokes bilinear nonlinearity $B(u, v) := -\Pi((u \cdot \nabla) v) \in \dot{H}^s$. -/
def nseB (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1)) : Hdot d s :=
  -lerayProj (advectHdot hs u v)
theorem nseB_def (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1)) :
    nseB hs u v = -lerayProj (advectHdot hs u v) := by rfl
@[simp] theorem fourierCoeff_nseB (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1))
    (n : Fin d → ℤ) : Hdot.fourierCoeff (nseB hs u v) n = if n = 0 then 0 else -modeProjVec n
      (∑' n₁ : Fin d → ℤ, (I * cvecDot (Hdot.fourierCoeff u n₁) (freqCVec n - freqCVec n₁)) •
        Hdot.fourierCoeff v (n - n₁)) := by by_cases hn : n = 0 <;> simp [nseB, hn]
theorem fourierCoeff_nseB_eq (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1))
    (n : Fin d → ℤ) : Hdot.fourierCoeff (nseB hs u v) n =
      -modeProjVec n (Hdot.fourierCoeff (advectHdot hs u v) n) := by simp [nseB]
@[simp] theorem isDivFree_nseB (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v : Hdot d (s + 1)) :
    IsDivFree (nseB hs u v) := by rw [isDivFree_def]; intro n; simp [nseB]

/-- Bilinear Sobolev estimate $\|B(u, v)\|_{\dot{H}^s} \le C \|u\| \|v\|$. -/
theorem norm_nseB_le (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖nseB hs u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hbd⟩ := norm_advectHdot_le hs
  exact ⟨C, hC, fun u v ↦ by rw [nseB, norm_neg]; exact (norm_lerayProj_le _).trans (hbd u v)⟩
theorem nseB_add_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ : Hdot d s) (v : Hdot d (s + 1)) :
    nseB hs (u₁ + u₂) v = nseB hs u₁ v + nseB hs u₂ v := by simp [nseB, advectHdot_add_left]; abel
theorem nseB_add_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v₁ v₂ : Hdot d (s + 1)) :
    nseB hs u (v₁ + v₂) = nseB hs u v₁ + nseB hs u v₂ := by
  simp [nseB, advectHdot_add_right]; abel
theorem nseB_sub_left (hs : (d : ℝ) / 2 < s) (u₁ u₂ : Hdot d s) (v : Hdot d (s + 1)) :
    nseB hs (u₁ - u₂) v = nseB hs u₁ v - nseB hs u₂ v := by simp [nseB, advectHdot_sub_left]; abel
theorem nseB_sub_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) (v₁ v₂ : Hdot d (s + 1)) :
    nseB hs u (v₁ - v₂) = nseB hs u v₁ - nseB hs u v₂ := by
  simp [nseB, advectHdot_sub_right]; abel
theorem nseB_smul_left (hs : (d : ℝ) / 2 < s) (r : ℝ) (u : Hdot d s) (v : Hdot d (s + 1)) :
    nseB hs (r • u) v = r • nseB hs u v := by simp [nseB, advectHdot_smul_left]
theorem nseB_smul_right (hs : (d : ℝ) / 2 < s) (r : ℝ) (u : Hdot d s) (v : Hdot d (s + 1)) :
    nseB hs u (r • v) = r • nseB hs u v := by simp [nseB, advectHdot_smul_right]
@[simp] theorem nseB_zero_left (hs : (d : ℝ) / 2 < s) (v : Hdot d (s + 1)) :
    nseB hs 0 v = 0 := by simp [nseB]
@[simp] theorem nseB_zero_right (hs : (d : ℝ) / 2 < s) (u : Hdot d s) :
    nseB hs u 0 = 0 := by simp [nseB]
theorem embed_advectHdot {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (hs₁ : (d : ℝ) / 2 < s₁) (u : Hdot d s₂)
    (v : Hdot d (s₂ + 1)) : Hdot.embed h (advectHdot (lt_of_lt_of_le hs₁ h) u v) =
      advectHdot hs₁ (Hdot.embed h u) (Hdot.embed (by linarith : s₁ + 1 ≤ s₂ + 1) v) := by
  ext n; simp
theorem embed_nseB {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (hs₁ : (d : ℝ) / 2 < s₁) (u : Hdot d s₂)
    (v : Hdot d (s₂ + 1)) : Hdot.embed h (nseB (lt_of_lt_of_le hs₁ h) u v) =
      nseB hs₁ (Hdot.embed h u) (Hdot.embed (by linarith : s₁ + 1 ≤ s₂ + 1) v) := by
  rw [nseB, nseB, map_neg, lerayProj_embed, embed_advectHdot]
private lemma cvecDot_freqCVec_sub_of_isDivFree {u : Hdot d s} (hu : IsDivFree u)
    (n n₁ : Fin d → ℤ) : cvecDot (u.fourierCoeff n₁) (freqCVec (n - n₁)) =
      cvecDot (u.fourierCoeff n₁) (freqCVec n) := by
  rw [freqCVec_sub, cvecDot_sub_right, (isDivFree_def u).mp hu n₁, sub_zero]

/-- Divergence-free identity $(u \cdot \nabla) v = \nabla \cdot (u \otimes v)$ on $\dot{H}^s$. -/
theorem advectHdot_embed_eq_matDivHdot_outerHdot (hs : (d : ℝ) / 2 < s) {u v : Hdot d (s + 1)}
    (hu : IsDivFree u) : advectHdot hs (Hdot.embed (by linarith : s ≤ s + 1) u) v =
      matDivHdot (outerHdot (show (d : ℝ) / 2 < s + 1 by linarith) u v) := by
  ext n i; by_cases hn : n = 0; · subst hn; simp
  have hsum := (outerHdot_mode_data (by linarith : (d : ℝ) / 2 < s + 1) u v).1 n
  let pr (j : Fin d) : StrongDual ℂ (CMat d) := EuclideanSpace.proj (j, i)
  let pi : StrongDual ℂ (CVec d) := EuclideanSpace.proj i
  have hcoord (j : Fin d) : I * (n j : ℂ) * (∑' n₁, outerCMat (u.fourierCoeff n₁)
      (v.fourierCoeff (n - n₁))) (j, i) = ∑' n₁, I * (n j : ℂ) *
      (u.fourierCoeff n₁ j * v.fourierCoeff (n - n₁) i) := by
    change I * (n j : ℂ) * pr j _ = _; rw [(pr j).map_tsum hsum, tsum_mul_left]; rfl
  rw [fourierCoeff_advectHdot_eq hs _ _ hn, fourierCoeff_matDivHdot_apply, fourierCoeff_outerHdot,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn, Finset.sum_congr rfl fun j _ ↦ hcoord j,
    ← Summable.tsum_finsetSum fun j _ ↦ (show Summable fun n₁ ↦ I * (n j : ℂ) *
      (u.fourierCoeff n₁ j * v.fourierCoeff (n - n₁) i) from ((pr j).summable hsum).mul_left _)]
  change pi _ = _; rw [pi.map_tsum ((advectHdot_mode_data hs _ v).1 n)]
  refine tsum_congr fun n₁ ↦ ?_
  simp only [Hdot.fourierCoeff_embed, cvecDot_freqCVec_sub_of_isDivFree hu, cvecDot_def,
    freqCVec_apply, Finset.mul_sum]
  change _ * v.fourierCoeff (n - n₁) i = _
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Divergence-free identity $B(u, v) = -\Pi \nabla \cdot (u \otimes v)$ on $\dot{H}^s$. -/
theorem nseB_embed_eq_neg_lerayProj_matDivHdot_outerHdot (hs : (d : ℝ) / 2 < s)
    {u v : Hdot d (s + 1)} (hu : IsDivFree u) :
    nseB hs (Hdot.embed (by linarith : s ≤ s + 1) u) v =
      -lerayProj (matDivHdot (outerHdot (show (d : ℝ) / 2 < s + 1 by linarith) u v)) := by
  rw [nseB, advectHdot_embed_eq_matDivHdot_outerHdot hs hu]

/-- $\sigma$-level divergence-free identity $-\Pi \nabla \cdot (u \otimes v) = B(u, v)$. -/
theorem neg_lerayProj_matDivHdot_outerHdot_eq_nseB {σ : ℝ} (hσ : (d : ℝ) / 2 < σ - 1)
    {u v : Hdot d σ} (hu : IsDivFree u) :
    -lerayProj (matDivHdot (HdotMat.embed (by linarith : σ - 1 + 1 ≤ σ)
        (outerHdot (by linarith : (d : ℝ) / 2 < σ) u v))) =
      nseB hσ (Hdot.embed (by linarith : σ - 1 ≤ σ) u)
        (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) v) := by
  rw [embed_outerHdot (by linarith : σ - 1 + 1 ≤ σ) (by linarith) u v,
    ← nseB_embed_eq_neg_lerayProj_matDivHdot_outerHdot hσ (by simpa using hu), show Hdot.embed
      (by linarith : σ - 1 ≤ σ - 1 + 1) (Hdot.embed (by linarith : σ - 1 + 1 ≤ σ) u) =
      Hdot.embed (by linarith : σ - 1 ≤ σ) u from Hdot.ext_fourierCoeff fun n ↦ by simp]
@[simp] theorem projShell_lerayProj (j : ℕ) (u : Hdot d s) :
    projShell j (lerayProj u) = lerayProj (projShell j u) := by ext n; simp; split_ifs <;> simp
@[simp] theorem projLe_lerayProj (J : ℕ) (u : Hdot d s) :
    projLe J (lerayProj u) = lerayProj (projLe J u) := by ext n; simp; split_ifs <;> simp
@[simp] theorem projGt_lerayProj (J : ℕ) (u : Hdot d s) :
    projGt J (lerayProj u) = lerayProj (projGt J u) := by ext n; simp; split_ifs <;> simp

/-- Lemma 2.4 (ii) on `advectHdot`. -/
theorem projShell_advectHdot_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ j : ℕ}
    (h : (k, ℓ) ∉ lambdaSet j) (u : Hdot d s) (v : Hdot d (s + 1)) :
    projShell j (advectHdot hs (projShell k u) (projShell ℓ v)) = 0 :=
  Hdot.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_projShell, Hdot.fourierCoeff_zero_elem]; split_ifs with hj <;> try rfl
    by_cases hn : n = 0; · subst hn; simp
    rw [fourierCoeff_advectHdot_eq hs _ _ hn]; refine (tsum_congr fun n₁ ↦ ?_).trans tsum_zero
    simp only [fourierCoeff_projShell]; split_ifs with hk hℓ
    · exact absurd (mem_freqShell_iff.mpr (by simpa [add_sub_cancel] using hj))
        (not_mem_lambdaSet_disjoint_sum h (mem_freqShell_iff.mpr hk) (mem_freqShell_iff.mpr hℓ))
    all_goals simp
theorem projGt_advectHdot_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ J : ℕ}
    (h : (k, ℓ) ∉ lambdaSet (J + 1)) (u : Hdot d s) (v : Hdot d (s + 1)) :
    projGt J (advectHdot hs (projShell k u) (projShell ℓ v)) = 0 :=
  Hdot.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_projGt, Hdot.fourierCoeff_zero_elem]; split_ifs with hJ <;> try rfl
    simpa [fourierCoeff_projShell] using congrArg (Hdot.fourierCoeff · n)
      (projShell_advectHdot_projShell_eq_zero hs (not_mem_lambdaSet_of_le hJ h) u v)

/-- Lemma 2.4 (ii) on `nseB`. -/
theorem projShell_nseB_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ j : ℕ}
    (h : (k, ℓ) ∉ lambdaSet j) (u : Hdot d s) (v : Hdot d (s + 1)) :
    projShell j (nseB hs (projShell k u) (projShell ℓ v)) = 0 := by
  simp [nseB, projShell_advectHdot_projShell_eq_zero hs h u v]
theorem projGt_nseB_projShell_eq_zero (hs : (d : ℝ) / 2 < s) {k ℓ J : ℕ}
    (h : (k, ℓ) ∉ lambdaSet (J + 1)) (u : Hdot d s) (v : Hdot d (s + 1)) :
    projGt J (nseB hs (projShell k u) (projShell ℓ v)) = 0 := by
  simp [nseB, projGt_advectHdot_projShell_eq_zero hs h u v]

/-- Compatibility of `advectHdot` with `torusAdvect` at every nonzero Fourier frequency. -/
theorem fourierCoeff_advectHdot_ofSmooth (hs : (d : ℝ) / 2 < s) {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0) (hg : IsSmoothVec g)
    (hg0 : vecFourierCoeff g 0 = 0) {n : Fin d → ℤ} (hn : n ≠ 0) :
    Hdot.fourierCoeff (advectHdot hs (Hdot.ofSmooth s f hf hf0)
      (Hdot.ofSmooth (s + 1) g hg hg0)) n = vecFourierCoeff (torusAdvect f g) n := by
  ext i; rw [fourierCoeff_advectHdot_eq hs _ _ hn, vecFourierCoeff_apply]
  have hfj := (isSmoothVec_def f).mp hf; have hgi := (isSmoothVec_def g).mp hg i
  have hmul j := hasSum_mFourierCoeff_mul (hfj j).continuous (hgi.torusPartial j).continuous n
  have hint j : Integrable (fun z : Torus d ↦ mFourier (-n) z • ((f z j : ℂ) *
      (torusPartial j (fun w ↦ g w i) z : ℂ))) := ((mFourier (-n)).continuous.smul
    ((Complex.continuous_ofReal.comp (hfj j).continuous).mul (Complex.continuous_ofReal.comp
      (hgi.torusPartial j).continuous))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun z : Torus d ↦ (torusAdvect f g z i : ℂ)) = fun z ↦ ∑ j : Fin d, (f z j : ℂ) *
      (torusPartial j (fun w ↦ g w i) z : ℂ) by funext z; simp, mFourierCoeff_eq_integral_volume]
  simp_rw [Finset.smul_sum]; rw [integral_finsetSum Finset.univ fun j _ ↦ hint j,
    Finset.sum_congr rfl fun j _ ↦ by rw [← mFourierCoeff_eq_integral_volume, ← (hmul j).tsum_eq],
    ← Summable.tsum_finsetSum fun j _ ↦ (hmul j).summable]
  let pi : StrongDual ℂ (CVec d) := EuclideanSpace.proj i
  change pi _ = _; rw [pi.map_tsum ((advectHdot_mode_data hs _ _).1 n)]
  refine tsum_congr fun n₁ ↦ ?_
  simp only [Hdot.fourierCoeff_ofSmooth, cvecDot_def, freqCVec_apply, Finset.mul_sum]
  change (∑ x, I * (vecFourierCoeff f n₁ x * ↑((n - n₁) x))) *
    vecFourierCoeff g (n - n₁) i = _
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mFourierCoeff_torusPartial hgi j (n - n₁), vecFourierCoeff_apply, vecFourierCoeff_apply]
    ring
theorem vecFourierCoeff_torusAdvect_zero_of_divFree {f g : Torus d → Vec d} (hf : IsSmoothVec f)
    (hg : IsSmoothVec g) (hdiv : torusDiv f = 0) : vecFourierCoeff (torusAdvect f g) 0 = 0 := by
  rw [← torusMatDiv_torusOuter_of_divFree hf hg hdiv]
  exact vecFourierCoeff_torusMatDiv_zero (hf.torusOuter hg)
private lemma vecFourierCoeff_neg (f : Torus d → Vec d) (n : Fin d → ℤ) :
    vecFourierCoeff (-f) n = (-1 : ℂ) • vecFourierCoeff f n := by
  simpa [neg_smul] using vecFourierCoeff_smul (-1 : ℝ) f n

/-- Compatibility of `nseB` with smooth classical advection `-(f · ∇) g` (mean-zero). -/
theorem nseB_ofSmooth (hs : (d : ℝ) / 2 < s) {f g : Torus d → Vec d} (hf : IsSmoothVec f)
    (hf0 : vecFourierCoeff f 0 = 0) (hg : IsSmoothVec g) (hg0 : vecFourierCoeff g 0 = 0)
    (h0 : vecFourierCoeff (-(torusAdvect f g)) 0 = 0) :
    nseB hs (Hdot.ofSmooth s f hf hf0) (Hdot.ofSmooth (s + 1) g hg hg0) =
      lerayProj (Hdot.ofSmooth s (-(torusAdvect f g)) (hf.torusAdvect hg).neg h0) := by
  ext n; by_cases hn : n = 0; · subst hn; simp
  rw [fourierCoeff_nseB_eq, fourierCoeff_advectHdot_ofSmooth hs hf hf0 hg hg0 hn,
    fourierCoeff_lerayProj, Hdot.fourierCoeff_ofSmooth, vecFourierCoeff_neg, modeProjVec_smul]
  simp
theorem nseB_ofSmooth_of_divFree (hs : (d : ℝ) / 2 < s) {f g : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0) (hdiv : torusDiv f = 0)
    (hg : IsSmoothVec g) (hg0 : vecFourierCoeff g 0 = 0) :
    nseB hs (Hdot.ofSmooth s f hf hf0) (Hdot.ofSmooth (s + 1) g hg hg0) =
      lerayProj (Hdot.ofSmooth s (-(torusAdvect f g)) (hf.torusAdvect hg).neg (by
        rw [vecFourierCoeff_neg, vecFourierCoeff_torusAdvect_zero_of_divFree hf hg hdiv,
          smul_zero])) :=
  nseB_ofSmooth hs hf hf0 hg hg0 _
private def modeProjVecCLM (n : Fin d → ℤ) : CVec d →L[ℂ] CVec d := LinearMap.mkContinuous
  { toFun := modeProjVec n, map_add' := modeProjVec_add n, map_smul' := modeProjVec_smul n }
  1 fun v ↦ (norm_modeProjVec_le n v).trans_eq (one_mul _).symm

/-- Symmetrized divergence-free quadratic Fourier formula. -/
theorem fourierCoeff_nseB_self_of_isDivFree (hs : (d : ℝ) / 2 < s) {u : Hdot d (s + 1)}
    (hu : IsDivFree u) {n : Fin d → ℤ} (hn : n ≠ 0) :
    Hdot.fourierCoeff (nseB hs (Hdot.embed (by linarith : s ≤ s + 1) u) u) n =
      -(I / 2 : ℂ) • ∑' n₁ : Fin d → ℤ, modeProjVec n
        (cvecDot (Hdot.fourierCoeff u n₁) (freqCVec n) • Hdot.fourierCoeff u (n - n₁) +
         cvecDot (Hdot.fourierCoeff u (n - n₁)) (freqCVec n) • Hdot.fourierCoeff u n₁) := by
  let T₁ n₁ := cvecDot (u.fourierCoeff n₁) (freqCVec n) • u.fourierCoeff (n - n₁)
  let T₂ n₁ := cvecDot (u.fourierCoeff (n - n₁)) (freqCVec n) • u.fourierCoeff n₁
  have hT₁ : Summable T₁ := (((advectHdot_mode_data hs (Hdot.embed (by linarith : s ≤ s + 1) u)
    u).1 n).const_smul (-I : ℂ)).congr fun n₁ ↦ by
      simp only [T₁, Hdot.fourierCoeff_embed, cvecDot_freqCVec_sub_of_isDivFree hu, smul_smul]
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hT₂ : Summable T₂ :=
    ((Equiv.subLeft n).summable_iff.mpr hT₁).congr fun n₁ ↦ by simp [T₁, T₂]
  change _ = -(I / 2 : ℂ) • ∑' n₁, modeProjVecCLM n (T₁ n₁ + T₂ n₁)
  rw [← (modeProjVecCLM n).map_tsum (hT₁.add hT₂), hT₁.tsum_add hT₂, show ∑' n₁, T₂ n₁ =
    ∑' n₁, T₁ n₁ by simpa [T₁, T₂, sub_sub_cancel] using (Equiv.subLeft n).tsum_eq T₁,
    ← two_smul ℂ, (modeProjVecCLM n).map_smul, smul_smul,
    show -(I / 2 : ℂ) * (2 : ℂ) = -I by ring, neg_smul, fourierCoeff_nseB_eq,
    fourierCoeff_advectHdot_eq hs _ _ hn, ← (modeProjVecCLM n).map_smul I,
    ← hT₁.tsum_const_smul I]
  change -modeProjVecCLM n _ = -modeProjVecCLM n _
  congr 2; exact tsum_congr fun n₁ ↦ by
    simp only [Hdot.fourierCoeff_embed, cvecDot_freqCVec_sub_of_isDivFree hu, T₁, smul_smul]

end Papers.arxiv_2610_23591
