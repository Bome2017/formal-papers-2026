module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28581.SpikedPlateau

/-!
# Calibrated Hard-Family Parameters and Rényi Entropy Gap

Formalization of the hard-family parameter calibration and the $> 2\varepsilon$ Rényi entropy
separation in Section 4.3 of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`).

## Main declarations

- `Papers.arxiv_2610_28581.calibratedGamma`: calibrated exponent
  $\gamma = \min(d \varepsilon, \log(K / 4))$.
- `Papers.arxiv_2610_28581.calibratedPlateauSize`: calibrated plateau size
  $r = \lceil e^\gamma \rceil_+$.
- `Papers.arxiv_2610_28581.calibratedSpike`: calibrated spike boost
  $\eta = e^{8 \varepsilon} - 1$.
- `Papers.arxiv_2610_28581.calibratedSpike_bounds` and
  `Papers.arxiv_2610_28581.calibratedPlateauSize_bounds`: validity inequalities
  $8 \varepsilon \le \eta \le 10 \varepsilon$, $1 \le r \le K / 2$, $r < k$, $\eta \le K - r$,
  and $r + 1 \le 3 e^{d \varepsilon}$.
- `Papers.arxiv_2610_28581.collisionProb_spikedPlateau_sub_plateauNull_ge` and
  `Papers.arxiv_2610_28581.collisionProb_plateauNull_le`: collision-probability lower bound on
  $P_d(p_j) - P_d(p_0)$ and upper bound on $P_d(p_0)$.
- `Papers.arxiv_2610_28581.exp_two_mul_le_collisionProb_spikedPlateau_div_plateauNull` and
  `Papers.arxiv_2610_28581.renyiEntropy_plateauNull_sub_spikedPlateau_gt_two_mul`:
  collision-probability ratio $P_d(p_j) / P_d(p_0) \ge e^{2 d \varepsilon}$ and Rényi entropy
  separation $H_d(p_0) - H_d(p_j) \ge \frac{2 d \varepsilon}{d - 1} > 2 \varepsilon$.

## Source correspondence

In `main.tex`:
- Section 4.3 parameter calibration and entropy gap (`\label{sec:entropy_lower}`, lines 638–670):
  `calibratedGamma`, `calibratedPlateauSize`, `calibratedSpike`, `calibratedSpike_bounds`,
  `calibratedPlateauSize_bounds`, `collisionProb_spikedPlateau_sub_plateauNull_ge`,
  `collisionProb_plateauNull_le`,
  `exp_two_mul_le_collisionProb_spikedPlateau_div_plateauNull`,
  `renyiEntropy_plateauNull_sub_spikedPlateau_gt_two_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2610_28581

/-! ### Section 4.3: Calibrated hard-family parameters and Rényi entropy separation -/

/-- Calibrated exponent $\gamma = \min(d\varepsilon, \log(K / 4))$ for the Rényi entropy lower
bound, where $K = k^{1 - 1/d}$. -/
def calibratedGamma (k d : ℕ) (ε : ℝ) : ℝ :=
  min ((d : ℝ) * ε) (Real.log (alphabetScale k d / 4))

/-- Definitional unfolding of `calibratedGamma k d ε`. -/
lemma calibratedGamma_def (k d : ℕ) (ε : ℝ) :
    calibratedGamma k d ε = min ((d : ℝ) * ε) (Real.log (alphabetScale k d / 4)) := by rfl

/-- Calibrated plateau cardinality $r = \lceil e^\gamma \rceil_+$ for the Rényi entropy lower
bound. -/
def calibratedPlateauSize (k d : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.exp (calibratedGamma k d ε)⌉₊

/-- Definitional unfolding of `calibratedPlateauSize k d ε`. -/
lemma calibratedPlateauSize_def (k d : ℕ) (ε : ℝ) :
    calibratedPlateauSize k d ε = ⌈Real.exp (calibratedGamma k d ε)⌉₊ := by rfl

/-- Calibrated relative spike amplitude $\eta = e^{8\varepsilon} - 1$ for the Rényi entropy lower
bound. -/
def calibratedSpike (ε : ℝ) : ℝ :=
  Real.exp (8 * ε) - 1

/-- Definitional unfolding of `calibratedSpike ε`. -/
lemma calibratedSpike_def (ε : ℝ) :
    calibratedSpike ε = Real.exp (8 * ε) - 1 := by rfl

/-- For $\varepsilon \in (0, 1 / 64]$, the calibrated spike $\eta = e^{8\varepsilon} - 1$ satisfies
$8\varepsilon \le \eta \le 10\varepsilon$ and $0 < \eta \le 1$. -/
theorem calibratedSpike_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) :
    8 * ε ≤ calibratedSpike ε ∧ calibratedSpike ε ≤ 10 * ε ∧
      0 < calibratedSpike ε ∧ calibratedSpike ε ≤ 1 := by
  rw [calibratedSpike_def]
  have hlow : 8 * ε ≤ Real.exp (8 * ε) - 1 := by linarith [Real.add_one_le_exp (8 * ε)]
  have hup : Real.exp (8 * ε) - 1 ≤ 10 * ε := by
    have h1 : 1 - 8 * ε ≤ Real.exp (-8 * ε) := by linarith [Real.add_one_le_exp (-8 * ε)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (8 * ε)).le
    have hcancel : Real.exp (-8 * ε) * Real.exp (8 * ε) = 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hcancel] at hmul
    have h45 : (4 / 5 : ℝ) ≤ 1 - 8 * ε := by linarith
    have h2 : (4 / 5 : ℝ) * (Real.exp (8 * ε) - 1) ≤ (1 - 8 * ε) * (Real.exp (8 * ε) - 1) :=
      mul_le_mul_of_nonneg_right h45 (by linarith)
    linarith
  exact ⟨hlow, hup, by linarith, by linarith⟩

/-- For $2 \le d$, $K = k^{1 - 1/d} \ge 4$, and $0 < \varepsilon \le 1 / 64$, the calibrated
plateau size $r = \lceil e^\gamma \rceil_+$ satisfies $1 \le r$, $r \le K / 2$, $r < k$,
$\eta \le K - r$, and $r + 1 \le 3 e^{d\varepsilon}$. -/
theorem calibratedPlateauSize_bounds {k d : ℕ} {ε : ℝ} (hd : 2 ≤ d)
    (hK : 4 ≤ alphabetScale k d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) :
    1 ≤ calibratedPlateauSize k d ε ∧
      (calibratedPlateauSize k d ε : ℝ) ≤ alphabetScale k d / 2 ∧
      calibratedPlateauSize k d ε < k ∧
      calibratedSpike ε ≤ alphabetScale k d - (calibratedPlateauSize k d ε : ℝ) ∧
      (calibratedPlateauSize k d ε : ℝ) + 1 ≤ 3 * Real.exp ((d : ℝ) * ε) := by
  have h1r : 1 ≤ calibratedPlateauSize k d ε := by
    rw [calibratedPlateauSize_def]
    exact Nat.lt_ceil.mpr (by simpa using Real.exp_pos (calibratedGamma k d ε))
  have hr_le_exp_add_one :
      (calibratedPlateauSize k d ε : ℝ) ≤ Real.exp (calibratedGamma k d ε) + 1 := by
    rw [calibratedPlateauSize_def]
    exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hexp_le_K4 : Real.exp (calibratedGamma k d ε) ≤ alphabetScale k d / 4 := by
    rw [calibratedGamma_def]
    exact (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq (Real.exp_log (by linarith))
  have hr_le_K2 : (calibratedPlateauSize k d ε : ℝ) ≤ alphabetScale k d / 2 := by linarith
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hd1 : (1 : ℝ) < (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hexp_ne : 1 - 1 / (d : ℝ) ≠ 0 := by
      have : 1 / (d : ℝ) < 1 := (div_lt_one (by linarith)).mpr hd1
      linarith
    have hK0 : alphabetScale 0 d = 0 := by
      rw [alphabetScale_def, Nat.cast_zero, Real.zero_rpow hexp_ne]
    linarith
  have hK_le_k : alphabetScale k d ≤ (k : ℝ) := alphabetScale_le_self hk1 (by omega)
  have hr_lt_k : calibratedPlateauSize k d ε < k := by
    have : (calibratedPlateauSize k d ε : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hη_le : calibratedSpike ε ≤ alphabetScale k d - (calibratedPlateauSize k d ε : ℝ) := by
    linarith [(calibratedSpike_bounds hε0 hε).2.2.2]
  have hr_add_one : (calibratedPlateauSize k d ε : ℝ) + 1 ≤ 3 * Real.exp ((d : ℝ) * ε) := by
    have hexp_le_du : Real.exp (calibratedGamma k d ε) ≤ Real.exp ((d : ℝ) * ε) := by
      rw [calibratedGamma_def]
      exact Real.exp_le_exp.mpr (min_le_left _ _)
    have hone_le_du : 1 ≤ Real.exp ((d : ℝ) * ε) := Real.one_le_exp (by positivity)
    linarith
  exact ⟨h1r, hr_le_K2, hr_lt_k, hη_le, hr_add_one⟩

private lemma sum_sdiff_univ_const {k : ℕ} (S : Finset (Fin k)) (c : ℝ) :
    ∑ _x ∈ (Finset.univ : Finset (Fin k)) \ S, c = ((k : ℝ) - (S.card : ℝ)) * c := by
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (S.card_le_univ.trans_eq (Fintype.card_fin k))]

private lemma pow_sub_pow_le_mul_pow_pred {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (d : ℕ) :
    v ^ d - u ^ d ≤ (d : ℝ) * v ^ (d - 1) * (v - u) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      have hv : 0 ≤ v := hu.trans huv
      have hsplit : v ^ (k + 1 + 1) - u ^ (k + 1 + 1) =
          v * (v ^ (k + 1) - u ^ (k + 1)) + u ^ (k + 1) * (v - u) := by ring
      have h1 : v * (v ^ (k + 1) - u ^ (k + 1)) ≤
          v * (((k + 1 : ℕ) : ℝ) * v ^ k * (v - u)) :=
        mul_le_mul_of_nonneg_left ih hv
      have h2 : u ^ (k + 1) * (v - u) ≤ v ^ (k + 1) * (v - u) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv (k + 1)) (sub_nonneg.mpr huv)
      rw [hsplit]
      push_cast at h1 ⊢
      calc
        v * (v ^ (k + 1) - u ^ (k + 1)) + u ^ (k + 1) * (v - u)
          ≤ v * ((k + 1 : ℝ) * v ^ k * (v - u)) + v ^ (k + 1) * (v - u) := add_le_add h1 h2
        _ = (k + 1 + 1 : ℝ) * v ^ (k + 1) * (v - u) := by rw [pow_succ']; ring

private lemma mul_pow_pred_le_pow_sub_pow {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (d : ℕ) :
    (d : ℝ) * u ^ (d - 1) * (v - u) ≤ v ^ d - u ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      have hsplit : v ^ (k + 1 + 1) - u ^ (k + 1 + 1) =
          u * (v ^ (k + 1) - u ^ (k + 1)) + v ^ (k + 1) * (v - u) := by ring
      have h1 : u * (((k + 1 : ℕ) : ℝ) * u ^ k * (v - u)) ≤
          u * (v ^ (k + 1) - u ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left ih hu
      have h2 : u ^ (k + 1) * (v - u) ≤ v ^ (k + 1) * (v - u) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv (k + 1)) (sub_nonneg.mpr huv)
      rw [hsplit]
      push_cast at h1 ⊢
      calc
        (k + 1 + 1 : ℝ) * u ^ (k + 1) * (v - u)
          = u * ((k + 1 : ℝ) * u ^ k * (v - u)) + u ^ (k + 1) * (v - u) := by
            rw [pow_succ']; ring
        _ ≤ u * (v ^ (k + 1) - u ^ (k + 1)) + v ^ (k + 1) * (v - u) := add_le_add h1 h2

/-- **Lower bound on the collision probability shift $P_d(p_j) - P_d(p_0)$**: for $1 \le d$,
$K = k^{1 - 1/d} > 0$, $|S| \le K$, $|S| < k$, $0 \le \eta \le K - |S|$, and $j \in S$,
$P_d(p_j) - P_d(p_0) \ge (1 - 1 / K) (1 / K)^d ((1 + \eta)^d - 1)$. -/
theorem collisionProb_spikedPlateau_sub_plateauNull_ge {k d : ℕ} (hd : 1 ≤ d)
    (S : Finset (Fin k)) {η : ℝ} (hK : 0 < alphabetScale k d)
    (hSK : (S.card : ℝ) ≤ alphabetScale k d) (hSk : S.card < k) (hη0 : 0 ≤ η)
    (hη : η ≤ alphabetScale k d - (S.card : ℝ)) {j : Fin k} (hj : j ∈ S) :
    (1 - 1 / alphabetScale k d) * (1 / alphabetScale k d) ^ d * ((1 + η) ^ d - 1) ≤
      collisionProb d (spikedPlateauPMF S (alphabetScale k d) η hK hSk hη0 hη j) -
        collisionProb d (plateauNullPMF S (alphabetScale k d) hK hSK hSk) := by
  let K : ℝ := alphabetScale k d
  let a : ℝ := 1 / K
  let h : ℝ := η / K
  let r : ℝ := (S.card : ℝ)
  have hkr : 0 < (k : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hSk)
  let b : ℝ := (1 - r / K) / ((k : ℝ) - r)
  let b' : ℝ := (1 - r / K - h) / ((k : ℝ) - r)
  have ha_pos : 0 < a := one_div_pos.mpr hK
  have hh_nn : 0 ≤ h := div_nonneg hη0 hK.le
  have hb'_nn : 0 ≤ b' := by
    have : 0 ≤ 1 - r / K - h := by
      dsimp [h]
      have : (r + η) / K ≤ 1 := (div_le_one hK).mpr (by linarith)
      linarith [add_div r η K]
    exact div_nonneg this hkr.le
  have hb'_le_b : b' ≤ b := div_le_div_of_nonneg_right (by linarith) hkr.le
  have hdiff_exact :
      collisionProb d (spikedPlateauPMF S K η hK hSk hη0 hη j) -
        collisionProb d (plateauNullPMF S K hK hSK hSk) =
      ((a + h) ^ d - a ^ d) - ((k : ℝ) - r) * (b ^ d - b' ^ d) := by
    rw [collisionProb_def, collisionProb_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS_sum : ∑ x ∈ S,
        ((spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal ^ d -
          (plateauNullPMF S K hK hSK hSk x).toReal ^ d) = (a + h) ^ d - a ^ d := by
      have hS_term : ∀ x ∈ S,
          (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal ^ d -
            (plateauNullPMF S K hK hSK hSk x).toReal ^ d =
          if x = j then (a + h) ^ d - a ^ d else 0 := fun x hx ↦ by
        rw [plateauNullPMF_toReal_of_mem S K hK hSK hSk hx]
        by_cases hxj : x = j
        · subst hxj
          rw [spikedPlateauPMF_toReal_self S K η hK hSk hη0 hη hj, ite_eq_left rfl]
          dsimp [a, h]; rw [add_div]
        · rw [spikedPlateauPMF_toReal_of_mem_of_ne S K η hK hSk hη0 hη hj hx hxj,
            ite_eq_right hxj, sub_self]
      rw [Finset.sum_congr rfl hS_term, Finset.sum_ite_eq' S j, ite_eq_left hj]
    have hU_sum : ∑ x ∈ (Finset.univ : Finset (Fin k)) \ S,
        ((spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal ^ d -
          (plateauNullPMF S K hK hSK hSk x).toReal ^ d) =
        -((k : ℝ) - r) * (b ^ d - b' ^ d) := by
      have hU_term : ∀ x ∈ (Finset.univ : Finset (Fin k)) \ S,
          (spikedPlateauPMF S K η hK hSk hη0 hη j x).toReal ^ d -
            (plateauNullPMF S K hK hSK hSk x).toReal ^ d = b' ^ d - b ^ d := fun x hx ↦ by
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        rw [spikedPlateauPMF_toReal_of_notMem S K η hK hSk hη0 hη hj hxS,
          plateauNullPMF_toReal_of_notMem S K hK hSK hSk hxS]
      rw [Finset.sum_congr rfl hU_term, sum_sdiff_univ_const]; dsimp [r]; ring
    rw [hS_sum, hU_sum]; ring
  rw [hdiff_exact]
  have hbb' : b - b' = h / ((k : ℝ) - r) := by dsimp [b, b']; ring
  have hfloor_loss : ((k : ℝ) - r) * (b ^ d - b' ^ d) ≤
      (b * K) ^ (d - 1) * ((a + h) ^ d - a ^ d) := by
    have h1 := pow_sub_pow_le_mul_pow_pred hb'_nn hb'_le_b d
    rw [hbb'] at h1
    have h1' : ((k : ℝ) - r) * (b ^ d - b' ^ d) ≤ (d : ℝ) * b ^ (d - 1) * h := by
      calc
        ((k : ℝ) - r) * (b ^ d - b' ^ d)
          ≤ ((k : ℝ) - r) * ((d : ℝ) * b ^ (d - 1) * (h / ((k : ℝ) - r))) :=
            mul_le_mul_of_nonneg_left h1 hkr.le
        _ = (d : ℝ) * b ^ (d - 1) * h := by field_simp [hkr.ne']
    have h2 := mul_pow_pred_le_pow_sub_pow ha_pos.le (by linarith : a ≤ a + h) d
    rw [add_sub_cancel_left] at h2
    have hba : (d : ℝ) * b ^ (d - 1) * h =
        (b * K) ^ (d - 1) * ((d : ℝ) * a ^ (d - 1) * h) := by
      dsimp [a]
      rw [mul_pow, one_div_pow]
      have hKd1 : K ^ (d - 1) ≠ 0 := pow_ne_zero _ hK.ne'
      field_simp [hKd1]
    have hb_nn : 0 ≤ b := hb'_nn.trans hb'_le_b
    exact h1'.trans (hba ▸ mul_le_mul_of_nonneg_left h2 (pow_nonneg (mul_nonneg hb_nn hK.le) _))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_le_k : K ≤ (k : ℝ) := alphabetScale_le_self (by omega) hd
  have hb_le_inv_k : b ≤ 1 / (k : ℝ) := by
    dsimp [b]
    rw [div_le_div_iff₀ hkr hk_pos]
    have hrk : r / (k : ℝ) ≤ r / K :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK hK_le_k
    have hmul : (1 - r / K) * (k : ℝ) ≤ (1 - r / (k : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    have hrk_cancel : (1 - r / (k : ℝ)) * (k : ℝ) = (k : ℝ) - r := by field_simp [hk_pos.ne']
    linarith
  have hba_pow_le : (b * K) ^ (d - 1) ≤ 1 / K := by
    have hb_nn : 0 ≤ b := hb'_nn.trans hb'_le_b
    have hba_le : b * K ≤ K / (k : ℝ) := by
      rw [div_eq_mul_one_div K (k : ℝ), mul_comm K]
      exact mul_le_mul_of_nonneg_right hb_le_inv_k hK.le
    calc
      (b * K) ^ (d - 1) ≤ (K / (k : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (mul_nonneg hb_nn hK.le) hba_le (d - 1)
      _ = 1 / K := by
        rw [div_pow, ← alphabetScale_pow (k := k) hd]
        have hK_pow : K ^ d = K ^ (d - 1) * K := by rw [← pow_succ, Nat.sub_add_cancel hd]
        rw [hK_pow]
        have hKd1 : K ^ (d - 1) ≠ 0 := pow_ne_zero _ hK.ne'
        field_simp [hKd1, hK.ne']
  have hgain_eq : (a + h) ^ d - a ^ d = a ^ d * ((1 + η) ^ d - 1) := by
    have hah : a + h = a * (1 + η) := by dsimp [a, h]; ring
    rw [hah, mul_pow]; ring
  have hgain_nn : 0 ≤ (a + h) ^ d - a ^ d := by
    rw [hgain_eq]
    exact mul_nonneg (pow_nonneg ha_pos.le d) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have hfloor_le : ((k : ℝ) - r) * (b ^ d - b' ^ d) ≤ (1 / K) * ((a + h) ^ d - a ^ d) :=
    hfloor_loss.trans (mul_le_mul_of_nonneg_right hba_pow_le hgain_nn)
  calc
    (1 - 1 / K) * (1 / K) ^ d * ((1 + η) ^ d - 1)
      = (1 - 1 / K) * ((a + h) ^ d - a ^ d) := by rw [hgain_eq]; dsimp [a]; ring
    _ ≤ ((a + h) ^ d - a ^ d) - ((k : ℝ) - r) * (b ^ d - b' ^ d) := by linarith

/-- **Upper bound on the null collision probability $P_d(p_0)$**: for $1 \le d$,
$K = k^{1 - 1/d} > 0$, $|S| \le K$, and $|S| < k$,
$P_d(p_0) \le (|S| + 1) (1 / K)^d$. -/
theorem collisionProb_plateauNull_le {k d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin k))
    (hK : 0 < alphabetScale k d) (hSK : (S.card : ℝ) ≤ alphabetScale k d) (hSk : S.card < k) :
    collisionProb d (plateauNullPMF S (alphabetScale k d) hK hSK hSk) ≤
      ((S.card : ℝ) + 1) * (1 / alphabetScale k d) ^ d := by
  let K : ℝ := alphabetScale k d
  let r : ℝ := (S.card : ℝ)
  have hkr : 0 < (k : ℝ) - r := sub_pos.mpr (Nat.cast_lt.mpr hSk)
  let b : ℝ := (1 - r / K) / ((k : ℝ) - r)
  rw [collisionProb_def, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hS_sum : ∑ x ∈ S, (plateauNullPMF S K hK hSK hSk x).toReal ^ d = r * (1 / K) ^ d := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [plateauNullPMF_toReal_of_mem S K hK hSK hSk hx], Finset.sum_const, nsmul_eq_mul]
  have hU_sum : ∑ x ∈ (Finset.univ : Finset (Fin k)) \ S,
      (plateauNullPMF S K hK hSK hSk x).toReal ^ d = ((k : ℝ) - r) * b ^ d := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [plateauNullPMF_toReal_of_notMem S K hK hSK hSk (Finset.mem_sdiff.mp hx).2],
      sum_sdiff_univ_const]
  rw [hS_sum, hU_sum]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_le_k : K ≤ (k : ℝ) := alphabetScale_le_self (by omega) hd
  have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr ((div_le_one hK).mpr hSK)) hkr.le
  have hb_le_inv_k : b ≤ 1 / (k : ℝ) := by
    dsimp [b]
    rw [div_le_div_iff₀ hkr hk_pos]
    have hrk : r / (k : ℝ) ≤ r / K :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK hK_le_k
    have hmul : (1 - r / K) * (k : ℝ) ≤ (1 - r / (k : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
    have hrk_cancel : (1 - r / (k : ℝ)) * (k : ℝ) = (k : ℝ) - r := by field_simp [hk_pos.ne']
    linarith
  have hr_nn : 0 ≤ r := Nat.cast_nonneg S.card
  have hfloor_le : ((k : ℝ) - r) * b ^ d ≤ (1 / K) ^ d := by
    calc
      ((k : ℝ) - r) * b ^ d ≤ (k : ℝ) * (1 / (k : ℝ)) ^ d :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ hb_nn hb_le_inv_k d)
          (pow_nonneg hb_nn d) hk_pos.le
      _ = (1 / K) ^ d := by
        rw [one_div_pow, one_div_pow]
        have hk_pow : (k : ℝ) ^ d = (k : ℝ) * K ^ d := by
          rw [alphabetScale_pow (k := k) hd, mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
        rw [hk_pow]
        have hKd : K ^ d ≠ 0 := pow_ne_zero _ hK.ne'
        field_simp [hk_pos.ne', hKd]
  linarith

private lemma one_add_exp_eight_sub_one_div_four_exp_ge {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (2 * u) ≤ 1 + (Real.exp (8 * u) - 1) / (4 * Real.exp u) := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have h1 : 2 * Real.exp u ≤ 1 + Real.exp (2 * u) := by
    have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
    have hexp2 : Real.exp (2 * u) = (Real.exp u) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    linarith
  have h4 : Real.exp u ≤ Real.exp (4 * u) := Real.exp_le_exp.mpr (by linarith)
  have h6 : Real.exp u ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by linarith)
  have hsum4 : 4 * Real.exp u ≤
      1 + Real.exp (2 * u) + Real.exp (4 * u) + Real.exp (6 * u) := by linarith
  have h2u_nn : 0 ≤ Real.exp (2 * u) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hprod := mul_le_mul_of_nonneg_left hsum4 h2u_nn
  have hfact : (Real.exp (2 * u) - 1) *
      (1 + Real.exp (2 * u) + Real.exp (4 * u) + Real.exp (6 * u)) =
      Real.exp (8 * u) - 1 := by
    have he4 : Real.exp (4 * u) = Real.exp (2 * u) * Real.exp (2 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he6 : Real.exp (6 * u) = Real.exp (2 * u) * Real.exp (2 * u) * Real.exp (2 * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he8 : Real.exp (8 * u) =
        Real.exp (2 * u) * Real.exp (2 * u) * Real.exp (2 * u) * Real.exp (2 * u) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [he4, he6, he8]; ring
  rw [hfact] at hprod
  have hdiv : Real.exp (2 * u) - 1 ≤ (Real.exp (8 * u) - 1) / (4 * Real.exp u) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Collision probability ratio lower bound at the calibrated parameters**: for $2 \le d$,
$K = k^{1 - 1/d} \ge 4$, $0 < \varepsilon \le 1 / 64$, $|S| = \lceil e^\gamma \rceil_+$, and
$j \in S$, $P_d(p_j) / P_d(p_0) \ge e^{2 d \varepsilon}$. -/
theorem exp_two_mul_le_collisionProb_spikedPlateau_div_plateauNull {k d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hK : 4 ≤ alphabetScale k d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    {S : Finset (Fin k)} (hScard : S.card = calibratedPlateauSize k d ε) {j : Fin k}
    (hj : j ∈ S) :
    have hB := calibratedPlateauSize_bounds hd hK hε0 hε
    have hηB := calibratedSpike_bounds hε0 hε
    Real.exp (2 * (d : ℝ) * ε) ≤
      collisionProb d (spikedPlateauPMF S (alphabetScale k d) (calibratedSpike ε)
        (by linarith) (hScard ▸ hB.2.2.1) hηB.2.2.1.le (hScard ▸ hB.2.2.2.1) j) /
      collisionProb d (plateauNullPMF S (alphabetScale k d)
        (by linarith) (by linarith [hScard ▸ hB.2.1]) (hScard ▸ hB.2.2.1)) := by
  intro hB hηB
  have hK0 : 0 < alphabetScale k d := by linarith
  have hSK : (S.card : ℝ) ≤ alphabetScale k d := by linarith [hScard ▸ hB.2.1]
  have hSk : S.card < k := hScard ▸ hB.2.2.1
  have hη0 : 0 ≤ calibratedSpike ε := hηB.2.2.1.le
  have hη : calibratedSpike ε ≤ alphabetScale k d - (S.card : ℝ) := hScard ▸ hB.2.2.2.1
  let p₀ := plateauNullPMF S (alphabetScale k d) hK0 hSK hSk
  let pⱼ := spikedPlateauPMF S (alphabetScale k d) (calibratedSpike ε) hK0 hSk hη0 hη j
  have hP0_pos : 0 < collisionProb d p₀ := collisionProb_pos d p₀
  have hdiff := collisionProb_spikedPlateau_sub_plateauNull_ge (by omega) S hK0 hSK hSk hη0 hη hj
  have hP0_le := collisionProb_plateauNull_le (by omega) S hK0 hSK hSk
  let u : ℝ := (d : ℝ) * ε
  have hu : 0 ≤ u := by positivity
  have h1η_pow : (1 + calibratedSpike ε) ^ d = Real.exp (8 * u) := by
    rw [calibratedSpike_def, add_sub_cancel, ← Real.exp_nat_mul]
    congr 1; dsimp [u]; ring
  rw [h1η_pow] at hdiff
  have h34 : (3 / 4 : ℝ) ≤ 1 - 1 / alphabetScale k d := by
    have : 1 / alphabetScale k d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK
    linarith
  have ha_pow_pos : 0 < (1 / alphabetScale k d) ^ d := pow_pos (one_div_pos.mpr hK0) d
  have h8u_nn : 0 ≤ Real.exp (8 * u) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hdiff' : (3 / 4 : ℝ) * (1 / alphabetScale k d) ^ d * (Real.exp (8 * u) - 1) ≤
      collisionProb d pⱼ - collisionProb d p₀ :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h34 ha_pow_pos.le) h8u_nn).trans hdiff
  have hP0_le' : collisionProb d p₀ ≤ 3 * Real.exp u * (1 / alphabetScale k d) ^ d := by
    have hr3 : (S.card : ℝ) + 1 ≤ 3 * Real.exp u := by simpa only [hScard, u] using hB.2.2.2.2
    exact hP0_le.trans (mul_le_mul_of_nonneg_right hr3 ha_pow_pos.le)
  have hratio_sub : (Real.exp (8 * u) - 1) / (4 * Real.exp u) ≤
      (collisionProb d pⱼ - collisionProb d p₀) / collisionProb d p₀ := by
    have h1 : (Real.exp (8 * u) - 1) / (4 * Real.exp u) =
        ((3 / 4 : ℝ) * (1 / alphabetScale k d) ^ d * (Real.exp (8 * u) - 1)) /
          (3 * Real.exp u * (1 / alphabetScale k d) ^ d) := by
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      field_simp [ha_pow_pos.ne', hexp_ne]
    rw [h1]
    exact div_le_div₀ ((by positivity : 0 ≤ (3 / 4 : ℝ) * _ * _).trans hdiff')
      hdiff' hP0_pos hP0_le'
  have hdiv_eq : collisionProb d pⱼ / collisionProb d p₀ =
      1 + (collisionProb d pⱼ - collisionProb d p₀) / collisionProb d p₀ := by
    field_simp [hP0_pos.ne']; ring
  rw [hdiv_eq, show 2 * (d : ℝ) * ε = 2 * u by dsimp [u]; ring]
  exact (one_add_exp_eight_sub_one_div_four_exp_ge hu).trans (add_le_add_right hratio_sub 1)

/-- **Rényi entropy gap between the plateau null $p_0$ and each spiked alternative $p_j$**: for
$2 \le d$, $K = k^{1 - 1/d} \ge 4$, $0 < \varepsilon \le 1 / 64$, $|S| = \lceil e^\gamma \rceil_+$,
and $j \in S$, $H_d(p_0) - H_d(p_j) \ge \frac{2 d \varepsilon}{d - 1} > 2\varepsilon$. -/
theorem renyiEntropy_plateauNull_sub_spikedPlateau_gt_two_mul {k d : ℕ} {ε : ℝ}
    (hd : 2 ≤ d) (hK : 4 ≤ alphabetScale k d) (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    {S : Finset (Fin k)} (hScard : S.card = calibratedPlateauSize k d ε) {j : Fin k}
    (hj : j ∈ S) :
    have hB := calibratedPlateauSize_bounds hd hK hε0 hε
    have hηB := calibratedSpike_bounds hε0 hε
    2 * ε <
      renyiEntropy d (plateauNullPMF S (alphabetScale k d)
        (by linarith) (by linarith [hScard ▸ hB.2.1]) (hScard ▸ hB.2.2.1)) -
      renyiEntropy d (spikedPlateauPMF S (alphabetScale k d) (calibratedSpike ε)
        (by linarith) (hScard ▸ hB.2.2.1) hηB.2.2.1.le (hScard ▸ hB.2.2.2.1) j) := by
  intro hB hηB
  have hK0 : 0 < alphabetScale k d := by linarith
  have hSK : (S.card : ℝ) ≤ alphabetScale k d := by linarith [hScard ▸ hB.2.1]
  have hSk : S.card < k := hScard ▸ hB.2.2.1
  have hη0 : 0 ≤ calibratedSpike ε := hηB.2.2.1.le
  have hη : calibratedSpike ε ≤ alphabetScale k d - (S.card : ℝ) := hScard ▸ hB.2.2.2.1
  let p₀ := plateauNullPMF S (alphabetScale k d) hK0 hSK hSk
  let pⱼ := spikedPlateauPMF S (alphabetScale k d) (calibratedSpike ε) hK0 hSk hη0 hη j
  have hP0_pos : 0 < collisionProb d p₀ := collisionProb_pos d p₀
  have hPj_pos : 0 < collisionProb d pⱼ := collisionProb_pos d pⱼ
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsub_eq : renyiEntropy d p₀ - renyiEntropy d pⱼ =
      Real.log (collisionProb d pⱼ / collisionProb d p₀) / ((d : ℝ) - 1) := by
    rw [renyiEntropy_def, renyiEntropy_def, Real.log_div hPj_pos.ne' hP0_pos.ne']; ring
  rw [hsub_eq]
  have hratio := exp_two_mul_le_collisionProb_spikedPlateau_div_plateauNull
    hd hK hε0 hε hScard hj
  have hlog_ge : 2 * (d : ℝ) * ε ≤ Real.log (collisionProb d pⱼ / collisionProb d p₀) := by
    rw [← Real.log_exp (2 * (d : ℝ) * ε)]
    exact Real.log_le_log (Real.exp_pos _) hratio
  have hdiv_ge : (2 * (d : ℝ) * ε) / ((d : ℝ) - 1) ≤
      Real.log (collisionProb d pⱼ / collisionProb d p₀) / ((d : ℝ) - 1) :=
    div_le_div_of_nonneg_right hlog_ge hd1.le
  have hgt : 2 * ε < (2 * (d : ℝ) * ε) / ((d : ℝ) - 1) := by
    rw [lt_div_iff₀ hd1]; nlinarith
  exact hgt.trans_le hdiv_ge

end Papers.arxiv_2610_28581

end
