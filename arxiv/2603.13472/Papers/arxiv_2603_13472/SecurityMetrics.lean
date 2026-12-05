module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2603_13472.Defs
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_13472.Encryption

/-!
# Cryptographic Security, Differential, Statistical, and Perceptual Metrics

Formalization of the security and statistical analysis formulas of §6 (`main.tex:180–505` of
`arXiv:2603.13472`):

- **§6.1 Information Entropy** (`main.tex:182–188`): empirical pixel distribution `imagePixelPMF`,
  `imageEntropy` (via `Cslib.Probability.PMF.entropy`), upper bound $\le 8$ with equality iff
  uniform, and small-image entropy cap $\le \log_2(M N)$.
- **§6.3 Differential Attack Analysis (NPCR & UACI)** (`main.tex:221–258`): exact `npcr`, `uaci`,
  expected NPCR $= \frac{255}{256} \times 100\%$, exact expected pixel absolute difference
  $(x^2 - 255 x + 32640)/256$, pure-black and pure-white exact expectations ($127.5$ and
  $\mathrm{UACI} = 50\%$), and sharp bounds $64/255 \times 100\% \le \mathbb{E}[\mathrm{UACI}]
  \le 50\%$.
- **§6.4 MSE & PSNR** (`main.tex:293–301`): `mse`, `psnr` in `WithTop ℝ` ($\top$ on lossless
  reconstruction), and `mse_decrypt_encrypt = 0`, `psnr_decrypt_encrypt = ⊤`.
- **§6.5 Pearson Correlation** (`main.tex:320–333`): `pearsonCorr` symmetry, self-correlation $1$,
  and Cauchy–Schwarz bound $|\mathrm{Corr}| \le 1$.
- **§6.6 GLCM Texture Metrics** (`main.tex:369–390`): `glcmDissimilarity`, `glcmHomogeneity`,
  `glcmContrast`, `glcmEnergy`, range bounds, and diagonal characterizations.
- **§6.12 SSIM** (`main.tex:480–488`): `ssim`, `imageSSIM`, symmetry, self-similarity $= 1$,
  and sharp range $[-1, 1]$.
-/

public section

namespace Papers.arxiv_2603_13472

/-! ### §6.1 Information Entropy -/

/-- Empirical pixel-value probability mass function of an $M \times N$ grayscale image
(§6.1, `main.tex:186–188`). -/
noncomputable def imagePixelPMF {M N : ℕ} [NeZero M] [NeZero N] (I : Image M N) :
    PMF (BitVec 8) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)).map I

/-- Shannon information entropy $e(c) = -\sum p(c_i) \log_2 p(c_i)$ of an $M \times N$ 8-bit
grayscale image, defined directly via `Cslib.Probability.PMF.entropy` (§6.1, `main.tex:186`). -/
noncomputable def imageEntropy {M N : ℕ} [NeZero M] [NeZero N] (I : Image M N) : ℝ :=
  Cslib.Probability.PMF.entropy (imagePixelPMF I)

/-- Information entropy of any 8-bit image is nonnegative. -/
theorem imageEntropy_nonneg {M N : ℕ} [NeZero M] [NeZero N] (I : Image M N) :
    0 ≤ imageEntropy I :=
  Cslib.Probability.PMF.entropy_nonneg (imagePixelPMF I)

/-- Maximum entropy of any 8-bit pixel distribution is $8$ bits (§6.1, `main.tex:183`). -/
theorem bytePMF_entropy_le_eight (p : PMF (BitVec 8)) :
    Cslib.Probability.PMF.entropy p ≤ 8 := by
  have hle := Cslib.Probability.PMF.entropy_le_log_card p
  rw [card_bitVec8] at hle
  have hcard : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle
  norm_num at hle
  exact hle

/-- Information entropy of any 8-bit grayscale image is at most $8$ bits (§6.1, `main.tex:183`). -/
theorem imageEntropy_le_eight {M N : ℕ} [NeZero M] [NeZero N] (I : Image M N) :
    imageEntropy I ≤ 8 :=
  bytePMF_entropy_le_eight (imagePixelPMF I)

/-- Strict characterization of ideal 8-bit entropy: a distribution on `BitVec 8` attains
Shannon entropy $8$ if and only if it is the uniform distribution on all $256$ byte values. -/
theorem bytePMF_entropy_eq_eight_iff (p : PMF (BitVec 8)) :
    Cslib.Probability.PMF.entropy p = 8 ↔
      p = Cslib.Probability.PMF.uniformOfFintype (BitVec 8) := by
  constructor
  · intro hent
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum1 : ∑ a : BitVec 8, (p a).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    have hcard : (Fintype.card (BitVec 8) : ℝ) = 256 := by
      rw [card_bitVec8]
      norm_num
    have hlog256 : Real.log 256 = 8 * Real.log 2 := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [h256, Real.log_pow]
      norm_num
    let term : BitVec 8 → ℝ := fun a ↦
      Real.negMulLog (p a).toReal - (p a).toReal * Real.log 256 + (p a).toReal - 1 / 256
    have hterm_nonpos : ∀ a : BitVec 8, term a ≤ 0 := by
      intro a
      simp only [term]
      by_cases h0 : (p a).toReal = 0
      · simp [h0]
      · have hpos : 0 < (p a).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hinv_pos : 0 < (256 * (p a).toReal)⁻¹ := by positivity
        have hlog := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv, Real.log_mul (by norm_num) hpos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hcancel : (p a).toReal * ((256 * (p a).toReal)⁻¹ - 1) = 1 / 256 - (p a).toReal := by
          field_simp [hpos.ne']
        rw [hcancel] at hmul
        simp only [Real.negMulLog]
        linarith
    have hsum_term : ∑ a : BitVec 8, term a = 0 := by
      have hsum_ent : ∑ a : BitVec 8, Real.negMulLog (p a).toReal = 8 * Real.log 2 := by
        rw [Cslib.Probability.PMF.entropy_eq_sum] at hent
        exact (div_eq_iff hlog2.ne').mp hent
      simp only [term]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum_ent, hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, hlog256]
      ring
    have hterm_zero : ∀ a : BitVec 8, term a = 0 := by
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonpos (fun x _ ↦ hterm_nonpos x)).mp hsum_term a
        (Finset.mem_univ a)
    ext a
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
    have hpa : (p a).toReal = 1 / 256 := by
      have hta := hterm_zero a
      simp only [term] at hta
      by_cases h0 : (p a).toReal = 0
      · simp [h0] at hta
      · have hpos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hinv_pos : 0 < (256 * (p a).toReal)⁻¹ := by positivity
        have hlog_eq : Real.log (256 * (p a).toReal)⁻¹ = (256 * (p a).toReal)⁻¹ - 1 := by
          have h1 : (p a).toReal * Real.log (256 * (p a).toReal)⁻¹ =
              (p a).toReal * ((256 * (p a).toReal)⁻¹ - 1) := by
            rw [Real.log_inv, Real.log_mul (by norm_num) hpos.ne']
            have hcancel : (p a).toReal * ((256 * (p a).toReal)⁻¹ - 1) =
                1 / 256 - (p a).toReal := by
              field_simp [hpos.ne']
            rw [hcancel]
            simp only [Real.negMulLog] at hta
            linarith
          exact mul_left_cancel₀ hpos.ne' h1
        have h1 : (256 * (p a).toReal)⁻¹ = 1 := by
          by_contra hne
          have hlt := Real.log_lt_sub_one_of_pos hinv_pos hne
          linarith
        have h256 : 256 * (p a).toReal = 1 := inv_eq_one.mp h1
        linarith
    have hne_top : p a ≠ ⊤ := PMF.apply_ne_top p a
    have hcard_enn : (Fintype.card (BitVec 8) : ENNReal)⁻¹ = ENNReal.ofReal (1 / 256) := by
      rw [card_bitVec8, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 256)]
      norm_num
    rw [hcard_enn, ← hpa, ENNReal.ofReal_toReal hne_top]
  · intro hp
    rw [hp, Cslib.Probability.PMF.entropy_uniform, card_bitVec8]
    have hcard : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num

/-- Image entropy is bounded by $\log_2(M N)$ (§6.1, `main.tex:183`: smaller images inherently
exhibit lower entropy due to limited pixel diversity). -/
theorem imageEntropy_le_logb_size {M N : ℕ} [NeZero M] [NeZero N] (I : Image M N) :
    imageEntropy I ≤ Real.logb 2 ((M * N : ℕ) : ℝ) := by
  have hle :=
    Cslib.Probability.PMF.entropy_map_le (Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)) I
  rw [Cslib.Probability.PMF.entropy_uniform] at hle
  simpa [imageEntropy, imagePixelPMF, Fintype.card_prod] using hle

/-- Any image with fewer than $256$ pixels has entropy strictly less than $8$ bits. -/
theorem imageEntropy_lt_eight_of_size_lt {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M * N < 256) (I : Image M N) :
    imageEntropy I < 8 := by
  have hle := imageEntropy_le_logb_size I
  have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
  have hlt : Real.logb 2 ((M * N : ℕ) : ℝ) < Real.logb 2 (256 : ℝ) :=
    Real.logb_lt_logb (by norm_num) hpos (by exact_mod_cast hMN)
  have h8 : Real.logb 2 (256 : ℝ) = 8 := by
    have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  linarith

/-! ### §6.3 Differential Attack Analysis: NPCR and UACI -/

/-- Number of Pixel Change Rate (NPCR, in percent, §6.3, `main.tex:226`). -/
noncomputable def npcr {M N : ℕ} (O E : Image M N) : ℝ :=
  (∑ p : Fin M × Fin N, if O p ≠ E p then (1 : ℝ) else 0) / (M * N : ℝ) * 100

/-- Unified Average Changing Intensity (UACI, in percent, §6.3, `main.tex:238`). -/
noncomputable def uaci {M N : ℕ} (O E : Image M N) : ℝ :=
  (∑ p : Fin M × Fin N, |((O p).toNat : ℝ) - ((E p).toNat : ℝ)| / 255) / (M * N : ℝ) * 100

/-- Expected pixel-wise absolute intensity difference against a uniform 8-bit encrypted pixel:
$\mathbb{E}[|x - E|] = \frac{1}{256}\sum_{k=0}^{255} |x - k|$ (§6.3, `main.tex:243–244`). -/
noncomputable def expectedPixelAbsDiff (x : Fin 256) : ℝ :=
  (∑ k : Fin 256, |(x.val : ℝ) - (k.val : ℝ)|) / 256

/-- Expected NPCR of an image $O$ against a uniformly random encrypted image
$E \sim \mathrm{Unif}(\mathrm{Image}\ M\ N)$. -/
noncomputable def expectedNPCR {M N : ℕ} (O : Image M N) : ℝ :=
  ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal * npcr O E

/-- Expected UACI of an image $O$ against a uniformly random encrypted image
$E \sim \mathrm{Unif}(\mathrm{Image}\ M\ N)$. -/
noncomputable def expectedUACI {M N : ℕ} (O : Image M N) : ℝ :=
  ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal * uaci O E

private theorem uniform_image_map_eval {M N : ℕ} (p : Fin M × Fin N) :
    (Cslib.Probability.PMF.uniformOfFintype (Image M N)).map (fun E : Image M N ↦ E p) =
      Cslib.Probability.PMF.uniformOfFintype (BitVec 8) := by
  classical
  let e : Image M N ≃ BitVec 8 × ({q : Fin M × Fin N // q ≠ p} → BitVec 8) :=
    { toFun := fun E ↦ (E p, fun q ↦ E q.1)
      invFun := fun pair q ↦ if h : q = p then pair.1 else pair.2 ⟨q, h⟩
      left_inv := fun E ↦ by
        funext q
        by_cases h : q = p <;> simp [h]
      right_inv := fun pair ↦ by
        rcases pair with ⟨b, rest⟩
        refine Prod.ext (by simp) ?_
        funext q
        simp [q.2] }
  ext b
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Fintype.sum_equiv e _
    (fun pair : BitVec 8 × ({q : Fin M × Fin N // q ≠ p} → BitVec 8) ↦
      if b = pair.1 then (Fintype.card (Image M N) : ENNReal)⁻¹ else 0) (fun E ↦ by simp [e])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_eq : Fintype.card (Image M N) =
        Fintype.card (BitVec 8) * Fintype.card ({q : Fin M × Fin N // q ≠ p} → BitVec 8) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [hcard_eq, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
      mul_comm ((Fintype.card (BitVec 8) : ENNReal)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  · intro x _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ b) hmem

/-- Exact expected NPCR against a uniform independent encrypted image is
$\frac{255}{256} \times 100\% = 99.609375\%$ (§6.3, Table 3, `main.tex:283–288`). -/
theorem expectedNPCR_eq {M N : ℕ} [NeZero M] [NeZero N] (O : Image M N) :
    expectedNPCR O = 255 / 256 * 100 := by
  have hMN : (M * N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos M) (NeZero.pos N)).ne'
  calc expectedNPCR O
      = ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
          ((∑ p : Fin M × Fin N, if O p ≠ E p then (1 : ℝ) else 0) / (M * N : ℝ) * 100) := rfl
    _ = (∑ E : Image M N, ∑ p : Fin M × Fin N,
          (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
            (if O p ≠ E p then (1 : ℝ) else 0)) / (M * N : ℝ) * 100 := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ = (∑ p : Fin M × Fin N,
          ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
            (if O p ≠ E p then (1 : ℝ) else 0)) / (M * N : ℝ) * 100 := by
        rw [Finset.sum_comm]
    _ = (∑ p : Fin M × Fin N,
          ∑ b : BitVec 8, (Cslib.Probability.PMF.uniformOfFintype (BitVec 8) b).toReal *
            (if O p ≠ b then (1 : ℝ) else 0)) / (M * N : ℝ) * 100 := by
        congr 2
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← uniform_image_map_eval p]
        exact (Cslib.Probability.PMF.sum_map_mul
          (Cslib.Probability.PMF.uniformOfFintype (Image M N))
          (fun E : Image M N ↦ E p) (fun b ↦ if O p ≠ b then (1 : ℝ) else 0)).symm
    _ = (∑ _p : Fin M × Fin N, (255 / 256 : ℝ)) / (M * N : ℝ) * 100 := by
        congr 2
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hconst : ∀ b : BitVec 8,
            (Cslib.Probability.PMF.uniformOfFintype (BitVec 8) b).toReal = (256 : ℝ)⁻¹ := by
          intro b
          rw [Cslib.Probability.PMF.uniformOfFintype_apply]
          rw [card_bitVec8, ENNReal.toReal_inv]
          norm_num
        simp_rw [hconst, ← Finset.mul_sum]
        have hsum_ne : (∑ b : BitVec 8, if O p ≠ b then (1 : ℝ) else 0) = 255 := by
          rw [Finset.sum_boole]
          have hcard : (Finset.univ.filter (fun b : BitVec 8 ↦ O p ≠ b)).card = 255 := by
            have hcompl : Finset.univ.filter (fun b : BitVec 8 ↦ O p ≠ b) =
                Finset.univ.erase (O p) := by
              ext b
              simp [ne_comm]
            rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              card_bitVec8]
          exact_mod_cast hcard
        rw [hsum_ne]
        ring
    _ = 255 / 256 * 100 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_div_cancel_left₀ _ hMN]

/-- Exact closed form for `expectedPixelAbsDiff`:
$\frac{1}{256}\sum_{k=0}^{255} |x - k| = \frac{x^2 - 255 x + 32640}{256}$. -/
theorem expectedPixelAbsDiff_eq (x : Fin 256) :
    expectedPixelAbsDiff x = ((x.val : ℝ) ^ 2 - 255 * (x.val : ℝ) + 32640) / 256 := by
  rw [expectedPixelAbsDiff]
  congr 1
  have hsum : ∑ k : Fin 256, |(x.val : ℝ) - (k.val : ℝ)| =
      (∑ k ∈ Finset.range (x.val + 1), ((x.val : ℝ) - (k : ℝ))) +
      (∑ k ∈ Finset.Ico (x.val + 1) 256, ((k : ℝ) - (x.val : ℝ))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ |(x.val : ℝ) - (k : ℝ)|) 256]
    have hsplit : Finset.range 256 = Finset.range (x.val + 1) ∪ Finset.Ico (x.val + 1) 256 := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (x.val + 1)) (Finset.Ico (x.val + 1) 256) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hle : (k : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
      exact abs_of_nonneg (by linarith)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hlt : (x.val : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk.1
      rw [abs_of_neg (by linarith)]
      ring
  rw [hsum]
  have hrange_sum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have h1 : ∑ k ∈ Finset.range (x.val + 1), ((x.val : ℝ) - (k : ℝ)) =
      (x.val : ℝ) * ((x.val : ℝ) + 1) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrange_sum]
    push_cast
    ring
  have h2 : ∑ k ∈ Finset.Ico (x.val + 1) 256, ((k : ℝ) - (x.val : ℝ)) =
      (255 - (x.val : ℝ)) * (256 - (x.val : ℝ)) / 2 := by
    have hsum_ico : ∑ k ∈ Finset.Ico (x.val + 1) 256, (k : ℝ) =
        (∑ k ∈ Finset.range 256, (k : ℝ)) - ∑ k ∈ Finset.range (x.val + 1), (k : ℝ) := by
      have hsub : Finset.range (x.val + 1) ⊆ Finset.range 256 :=
        Finset.range_mono (by omega)
      have hdiff : Finset.range 256 \ Finset.range (x.val + 1) = Finset.Ico (x.val + 1) 256 := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← hdiff, Finset.sum_sdiff_eq_sub hsub]
    rw [Finset.sum_sub_distrib, hsum_ico, hrange_sum, hrange_sum, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    have hcard_ico : ((256 - (x.val + 1) : ℕ) : ℝ) = 255 - (x.val : ℝ) := by
      have hx : x.val ≤ 255 := by omega
      have hnat : 256 - (x.val + 1) = 255 - x.val := by omega
      rw [hnat, Nat.cast_sub hx]
      norm_num
    rw [hcard_ico]
    push_cast
    ring
  rw [h1, h2]
  ring

/-- Pure black pixel ($x = 0$) has exact expected intensity difference $127.5$
(§6.3, Eq. 19, `main.tex:251`). -/
theorem expectedPixelAbsDiff_zero : expectedPixelAbsDiff 0 = 127.5 := by
  rw [expectedPixelAbsDiff_eq]
  norm_num

/-- Pure white pixel ($x = 255$) has exact expected intensity difference $127.5$
(§6.3, `main.tex:258`). -/
theorem expectedPixelAbsDiff_255 : expectedPixelAbsDiff ⟨255, by decide⟩ = 127.5 := by
  rw [expectedPixelAbsDiff_eq]
  norm_num

/-- Mid-gray pixel ($x = 127$) has exact expected intensity difference $64$ (showing that the
approximation $\approx 127.5$ at `main.tex:245` is off by almost a factor of $2$ for mid-gray). -/
theorem expectedPixelAbsDiff_127 : expectedPixelAbsDiff ⟨127, by decide⟩ = 64 := by
  rw [expectedPixelAbsDiff_eq]
  norm_num

/-- Sharp bounds on the pixel-wise expected absolute difference:
$64 \le \mathbb{E}[|x - E|] \le 127.5$ for all $x \in \mathrm{Fin}\ 256$. -/
theorem expectedPixelAbsDiff_bounds (x : Fin 256) :
    64 ≤ expectedPixelAbsDiff x ∧ expectedPixelAbsDiff x ≤ 127.5 := by
  rw [expectedPixelAbsDiff_eq]
  have hx0 : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
  have hx255 : (x.val : ℝ) ≤ 255 := by exact_mod_cast (show x.val ≤ 255 by omega)
  have hmid : (0 : ℝ) ≤ ((x.val : ℝ) - 127) * ((x.val : ℝ) - 128) := by
    rcases le_or_gt x.val 127 with h | h
    · have h1 : (x.val : ℝ) ≤ 127 := by exact_mod_cast h
      nlinarith
    · have h2 : (128 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast h
      nlinarith
  constructor <;> nlinarith

/-- Characterization of maximum pixel-wise expected difference:
$\mathbb{E}[|x - E|] = 127.5 \iff x = 0 \lor x = 255$. -/
theorem expectedPixelAbsDiff_eq_max_iff (x : Fin 256) :
    expectedPixelAbsDiff x = 127.5 ↔ x = 0 ∨ x = ⟨255, by decide⟩ := by
  rw [expectedPixelAbsDiff_eq]
  constructor
  · intro h
    have hprod : (x.val : ℝ) * ((x.val : ℝ) - 255) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h255
    · left
      exact Fin.ext (Nat.cast_eq_zero.mp h0)
    · right
      exact Fin.ext (by
        have hval : (x.val : ℝ) = 255 := by linarith
        exact_mod_cast hval)
  · rintro (rfl | rfl) <;> norm_num

/-- Reduction of full-image `expectedUACI` to the spatial average of `expectedPixelAbsDiff`. -/
theorem expectedUACI_eq_avg {M N : ℕ} (O : Image M N) :
    expectedUACI O =
      (∑ p : Fin M × Fin N, expectedPixelAbsDiff (O p).toFin / 255) / (M * N : ℝ) * 100 := by
  calc expectedUACI O
      = ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
          ((∑ p : Fin M × Fin N, |((O p).toNat : ℝ) - ((E p).toNat : ℝ)| / 255) /
            (M * N : ℝ) * 100) := rfl
    _ = (∑ E : Image M N, ∑ p : Fin M × Fin N,
          (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
            (|((O p).toNat : ℝ) - ((E p).toNat : ℝ)| / 255)) / (M * N : ℝ) * 100 := by
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ = (∑ p : Fin M × Fin N,
          ∑ E : Image M N, (Cslib.Probability.PMF.uniformOfFintype (Image M N) E).toReal *
            (|((O p).toNat : ℝ) - ((E p).toNat : ℝ)| / 255)) / (M * N : ℝ) * 100 := by
        rw [Finset.sum_comm]
    _ = (∑ p : Fin M × Fin N,
          ∑ b : BitVec 8, (Cslib.Probability.PMF.uniformOfFintype (BitVec 8) b).toReal *
            (|((O p).toNat : ℝ) - ((b).toNat : ℝ)| / 255)) / (M * N : ℝ) * 100 := by
        congr 2
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← uniform_image_map_eval p]
        exact (Cslib.Probability.PMF.sum_map_mul
          (Cslib.Probability.PMF.uniformOfFintype (Image M N))
          (fun E : Image M N ↦ E p)
          (fun b ↦ |((O p).toNat : ℝ) - ((b).toNat : ℝ)| / 255)).symm
    _ = (∑ p : Fin M × Fin N, expectedPixelAbsDiff (O p).toFin / 255) / (M * N : ℝ) * 100 := by
        congr 2
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [expectedPixelAbsDiff]
        have hconst : ∀ b : BitVec 8,
            (Cslib.Probability.PMF.uniformOfFintype (BitVec 8) b).toReal = (256 : ℝ)⁻¹ := by
          intro b
          rw [Cslib.Probability.PMF.uniformOfFintype_apply]
          rw [card_bitVec8, ENNReal.toReal_inv]
          norm_num
        simp_rw [hconst]
        have heq : ∑ b : BitVec 8, (256 : ℝ)⁻¹ * (|((O p).toNat : ℝ) - (b.toNat : ℝ)| / 255) =
            ∑ k : Fin 256, (256 : ℝ)⁻¹ * (|((O p).toFin.val : ℝ) - (k.val : ℝ)| / 255) := by
          refine Fintype.sum_equiv byteEquivFin _ _ fun b ↦ ?_
          simp only [BitVec.val_toFin, byteEquivFin_val]
        rw [heq, ← Finset.mul_sum, ← Finset.sum_div]
        ring

/-- Theoretical upper and lower bounds on expected UACI:
$\frac{64}{255} \times 100\% \le \mathbb{E}[\mathrm{UACI}(O, E)] \le 50\%$ (§6.3,
`main.tex:258`). -/
theorem expectedUACI_bounds {M N : ℕ} [NeZero M] [NeZero N] (O : Image M N) :
    64 / 255 * 100 ≤ expectedUACI O ∧ expectedUACI O ≤ 50 := by
  have hMN : (0 : ℝ) < (M * N : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
  rw [expectedUACI_eq_avg]
  have hlo : ∑ p : Fin M × Fin N, (64 / 255 : ℝ) ≤
      ∑ p : Fin M × Fin N, expectedPixelAbsDiff (O p).toFin / 255 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    linarith [(expectedPixelAbsDiff_bounds (O p).toFin).1]
  have hhi : ∑ p : Fin M × Fin N, expectedPixelAbsDiff (O p).toFin / 255 ≤
      ∑ p : Fin M × Fin N, (127.5 / 255 : ℝ) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    linarith [(expectedPixelAbsDiff_bounds (O p).toFin).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at hlo hhi
  constructor
  · have := div_le_div_of_nonneg_right hlo hMN.le
    rw [mul_div_cancel_left₀ _ hMN.ne'] at this
    linarith
  · have := div_le_div_of_nonneg_right hhi hMN.le
    rw [mul_div_cancel_left₀ _ hMN.ne'] at this
    linarith

/-- Exact expected UACI of a pure black image is $50\%$ (§6.3, `main.tex:249–257`). -/
theorem expectedUACI_zeroImage {M N : ℕ} [NeZero M] [NeZero N] :
    expectedUACI (zeroImage M N) = 50 := by
  have hMN : (M * N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos M) (NeZero.pos N)).ne'
  rw [expectedUACI_eq_avg]
  have hterm : ∀ p : Fin M × Fin N, expectedPixelAbsDiff (zeroImage M N p).toFin = 127.5 := by
    intro p
    simpa using expectedPixelAbsDiff_zero
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, mul_div_cancel_left₀ _ hMN]
  norm_num

/-- Exact expected UACI of a pure white image is $50\%$ (§6.3, `main.tex:258`). -/
theorem expectedUACI_whiteImage {M N : ℕ} [NeZero M] [NeZero N] :
    expectedUACI (whiteImage M N) = 50 := by
  have hMN : (M * N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos M) (NeZero.pos N)).ne'
  rw [expectedUACI_eq_avg]
  have hterm : ∀ p : Fin M × Fin N, expectedPixelAbsDiff (whiteImage M N p).toFin = 127.5 := by
    intro p
    simpa using expectedPixelAbsDiff_255
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, mul_div_cancel_left₀ _ hMN]
  norm_num

/-- Expected UACI attains its theoretical maximum of $50\%$ if and only if every pixel of $O$ is
pure black ($0$) or pure white ($255$). -/
theorem expectedUACI_eq_fifty_iff {M N : ℕ} [NeZero M] [NeZero N] (O : Image M N) :
    expectedUACI O = 50 ↔ ∀ p : Fin M × Fin N, O p = 0#8 ∨ O p = 255#8 := by
  have hMN : (0 : ℝ) < (M * N : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
  rw [expectedUACI_eq_avg]
  constructor
  · intro h p
    have hsum : ∑ q : Fin M × Fin N, (127.5 - expectedPixelAbsDiff (O q).toFin) = 0 := by
      have hdiv : (∑ q : Fin M × Fin N, expectedPixelAbsDiff (O q).toFin / 255) /
          (M * N : ℝ) = 127.5 / 255 := by linarith
      have h1 : ∑ q : Fin M × Fin N, expectedPixelAbsDiff (O q).toFin / 255 =
          (127.5 / 255) * (M * N : ℝ) := (div_eq_iff hMN.ne').mp hdiv
      rw [← Finset.sum_div] at h1
      have h2 : ∑ q : Fin M × Fin N, expectedPixelAbsDiff (O q).toFin =
          (M * N : ℝ) * 127.5 := by linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, h2]
      ring
    have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin M × Fin N)),
        0 ≤ 127.5 - expectedPixelAbsDiff (O q).toFin :=
      fun q _ ↦ by linarith [(expectedPixelAbsDiff_bounds (O q).toFin).2]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum p (Finset.mem_univ p)
    have hmax : expectedPixelAbsDiff (O p).toFin = 127.5 := by linarith
    rcases (expectedPixelAbsDiff_eq_max_iff (O p).toFin).mp hmax with h0 | h255
    · left
      exact BitVec.eq_of_toFin_eq h0
    · right
      exact BitVec.eq_of_toFin_eq h255
  · intro hall
    have hterm : ∀ p : Fin M × Fin N, expectedPixelAbsDiff (O p).toFin = 127.5 := by
      intro p
      rcases hall p with h0 | h255
      · rw [h0]; exact expectedPixelAbsDiff_zero
      · rw [h255]; exact expectedPixelAbsDiff_255
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_div_cancel_left₀ _ hMN.ne']
    norm_num

/-! ### §6.4 Mean Squared Error (MSE) and Peak Signal-to-Noise Ratio (PSNR) -/

/-- Mean Squared Error between two $M \times N$ grayscale images (§6.4, `main.tex:296`). -/
noncomputable def mse {M N : ℕ} (O D : Image M N) : ℝ :=
  (∑ p : Fin M × Fin N, (((O p).toNat : ℝ) - ((D p).toNat : ℝ)) ^ 2) / (M * N : ℝ)

/-- Peak Signal-to-Noise Ratio in `WithTop ℝ` (§6.4, `main.tex:299`), taking value $\top$ ($\infty$)
when $\mathrm{MSE} = 0$ (Table 4, `main.tex:310–314`). -/
noncomputable def psnr {M N : ℕ} (O D : Image M N) : WithTop ℝ :=
  if mse O D = 0 then ⊤ else (10 * Real.logb 10 (255 ^ 2 / mse O D) : ℝ)

/-- MSE is always nonnegative. -/
theorem mse_nonneg {M N : ℕ} (O D : Image M N) : 0 ≤ mse O D :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-- For nonempty images ($M, N > 0$), $\mathrm{MSE}(O, D) = 0 \iff O = D$. -/
theorem mse_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N] (O D : Image M N) :
    mse O D = 0 ↔ O = D := by
  have hMN : (M * N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos M) (NeZero.pos N)).ne'
  rw [mse, div_eq_zero_iff, or_iff_left hMN,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext p
    have hp := h p (Finset.mem_univ p)
    have hsub : ((O p).toNat : ℝ) = ((D p).toNat : ℝ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    exact BitVec.eq_of_toNat_eq (by exact_mod_cast hsub)
  · intro h p _
    rw [h, sub_self, zero_pow (by decide : 2 ≠ 0)]

/-- Exact decryption yields zero MSE and infinite PSNR ($\top$), matching Table 4
(`main.tex:308–314`). -/
theorem mse_and_psnr_decrypt_encrypt {M N : ℕ} [NeZero M] [NeZero N]
    (π : Equiv.Perm (Fin M × Fin N)) (R P : Image M N) :
    mse P (decryptImage π R (encryptImage π R P)) = 0 ∧
      psnr P (decryptImage π R (encryptImage π R P)) = ⊤ := by
  have hmse : mse P (decryptImage π R (encryptImage π R P)) = 0 := by
    rw [decryptImage_encryptImage, mse_eq_zero_iff]
  exact ⟨hmse, by simp [psnr, hmse]⟩

/-! ### §6.5 Pearson Correlation Analysis -/

/-- Sample mean $\bar{X} = \frac{1}{n} \sum_{i=1}^n X_i$. -/
noncomputable def sampleMean {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, X i) / n

/-- Centered sum of products $\sum_{i=1}^n (X_i - \bar{X})(Y_i - \bar{Y})$. -/
noncomputable def sampleCovSum {n : ℕ} (X Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (X i - sampleMean X) * (Y i - sampleMean Y)

/-- Centered sum of squares $\sum_{i=1}^n (X_i - \bar{X})^2$. -/
noncomputable def sampleVarSum {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (X i - sampleMean X) ^ 2

/-- Sample Pearson correlation coefficient (§6.5, `main.tex:328–330`). -/
noncomputable def pearsonCorr {n : ℕ} (X Y : Fin n → ℝ) : ℝ :=
  sampleCovSum X Y / (Real.sqrt (sampleVarSum X) * Real.sqrt (sampleVarSum Y))

/-- Formula equation for `sampleMean`. -/
theorem sampleMean_eq {n : ℕ} (X : Fin n → ℝ) :
    sampleMean X = (∑ i : Fin n, X i) / n := by rfl

/-- Formula equation for `sampleCovSum`. -/
theorem sampleCovSum_eq {n : ℕ} (X Y : Fin n → ℝ) :
    sampleCovSum X Y = ∑ i : Fin n, (X i - sampleMean X) * (Y i - sampleMean Y) := by rfl

/-- Formula equation for `sampleVarSum`. -/
theorem sampleVarSum_eq {n : ℕ} (X : Fin n → ℝ) :
    sampleVarSum X = ∑ i : Fin n, (X i - sampleMean X) ^ 2 := by rfl

/-- Sample variance sum is nonnegative. -/
theorem sampleVarSum_nonneg {n : ℕ} (X : Fin n → ℝ) : 0 ≤ sampleVarSum X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of Pearson correlation: $\mathrm{Corr}(X, Y) = \mathrm{Corr}(Y, X)$. -/
theorem pearsonCorr_symm {n : ℕ} (X Y : Fin n → ℝ) :
    pearsonCorr X Y = pearsonCorr Y X := by
  simp only [pearsonCorr, sampleCovSum]
  rw [mul_comm (Real.sqrt (sampleVarSum X))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Self-correlation equals $1$ for any non-constant sample ($\mathrm{Var}(X) > 0$). -/
theorem pearsonCorr_self {n : ℕ} {X : Fin n → ℝ} (hX : 0 < sampleVarSum X) :
    pearsonCorr X X = 1 := by
  have hcov : sampleCovSum X X = sampleVarSum X := by
    simp only [sampleCovSum, sampleVarSum]
    refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [pearsonCorr, hcov, Real.mul_self_sqrt hX.le, div_self hX.ne']

/-- Cauchy–Schwarz inequality for sample covariance:
$(\sum (X_i - \bar{X})(Y_i - \bar{Y}))^2 \le (\sum (X_i - \bar{X})^2)(\sum (Y_i - \bar{Y})^2)$. -/
theorem sampleCovSum_sq_le {n : ℕ} (X Y : Fin n → ℝ) :
    (sampleCovSum X Y) ^ 2 ≤ sampleVarSum X * sampleVarSum Y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ X i - sampleMean X)
    (fun i ↦ Y i - sampleMean Y)

/-- Pearson correlation lies in $[-1, 1]$ for non-constant samples (§6.5, `main.tex:328–331`). -/
theorem abs_pearsonCorr_le_one {n : ℕ} {X Y : Fin n → ℝ}
    (hX : 0 < sampleVarSum X) (hY : 0 < sampleVarSum Y) :
    |pearsonCorr X Y| ≤ 1 := by
  have hden : 0 < Real.sqrt (sampleVarSum X) * Real.sqrt (sampleVarSum Y) :=
    mul_pos (Real.sqrt_pos.mpr hX) (Real.sqrt_pos.mpr hY)
  rw [pearsonCorr, abs_div, abs_of_pos hden, div_le_one hden]
  have hcs := sampleCovSum_sq_le X Y
  have hsq : |sampleCovSum X Y| ^ 2 ≤
      (Real.sqrt (sampleVarSum X) * Real.sqrt (sampleVarSum Y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hY.le]
    exact hcs
  nlinarith [abs_nonneg (sampleCovSum X Y)]

/-! ### §6.6 Image Texture Analysis (GLCM) -/

/-- Normalized Gray-Level Co-occurrence Matrix predicate: entries are nonnegative and sum to $1$
(§6.6, `main.tex:371–389`). -/
def IsNormalizedGLCM {L : ℕ} (P : Fin L → Fin L → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∑ i : Fin L, ∑ j : Fin L, P i j = 1

/-- Characterization of `IsNormalizedGLCM`. -/
theorem isNormalizedGLCM_iff {L : ℕ} (P : Fin L → Fin L → ℝ) :
    IsNormalizedGLCM P ↔ (∀ i j, 0 ≤ P i j) ∧ ∑ i : Fin L, ∑ j : Fin L, P i j = 1 := by rfl

/-- GLCM Dissimilarity $\sum_{i,j} P(i,j) |i - j|$ (§6.6, `main.tex:374`). -/
noncomputable def glcmDissimilarity {L : ℕ} (P : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, P i j * |(i.val : ℝ) - (j.val : ℝ)|

/-- GLCM Homogeneity $\sum_{i,j} \frac{P(i,j)}{1 + |i - j|}$ (§6.6, `main.tex:378`). -/
noncomputable def glcmHomogeneity {L : ℕ} (P : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, P i j / (1 + |(i.val : ℝ) - (j.val : ℝ)|)

/-- GLCM Contrast $\sum_{i,j} (i - j)^2 P(i,j)$ (§6.6, `main.tex:382`). -/
noncomputable def glcmContrast {L : ℕ} (P : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, ((i.val : ℝ) - (j.val : ℝ)) ^ 2 * P i j

/-- GLCM Energy $\sum_{i,j} P(i,j)^2$ (§6.6, `main.tex:387`). -/
noncomputable def glcmEnergy {L : ℕ} (P : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, P i j ^ 2

/-- Evaluation equation for `glcmDissimilarity`. -/
theorem glcmDissimilarity_eq {L : ℕ} (P : Fin L → Fin L → ℝ) :
    glcmDissimilarity P = ∑ i : Fin L, ∑ j : Fin L, P i j * |(i.val : ℝ) - (j.val : ℝ)| := by rfl

/-- Evaluation equation for `glcmHomogeneity`. -/
theorem glcmHomogeneity_eq {L : ℕ} (P : Fin L → Fin L → ℝ) :
    glcmHomogeneity P =
      ∑ i : Fin L, ∑ j : Fin L, P i j / (1 + |(i.val : ℝ) - (j.val : ℝ)|) := by rfl

/-- Evaluation equation for `glcmContrast`. -/
theorem glcmContrast_eq {L : ℕ} (P : Fin L → Fin L → ℝ) :
    glcmContrast P = ∑ i : Fin L, ∑ j : Fin L, ((i.val : ℝ) - (j.val : ℝ)) ^ 2 * P i j := by rfl

/-- Evaluation equation for `glcmEnergy`. -/
theorem glcmEnergy_eq {L : ℕ} (P : Fin L → Fin L → ℝ) :
    glcmEnergy P = ∑ i : Fin L, ∑ j : Fin L, P i j ^ 2 := by rfl

/-- Sharp range bounds for GLCM Dissimilarity: $0 \le \mathrm{Dis}(P) \le L - 1$. -/
theorem glcmDissimilarity_bounds {L : ℕ} [NeZero L] {P : Fin L → Fin L → ℝ}
    (hP : IsNormalizedGLCM P) :
    0 ≤ glcmDissimilarity P ∧ glcmDissimilarity P ≤ (L : ℝ) - 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hP.1 i j) (abs_nonneg _)
  · calc glcmDissimilarity P
        ≤ ∑ i : Fin L, ∑ j : Fin L, P i j * ((L : ℝ) - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hP.1 i j)
          have hi : (i.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : i.val + 1 ≤ L := i.isLt
            exact_mod_cast (by linarith [show (i.val : ℝ) + 1 ≤ (L : ℝ) by exact_mod_cast this] :
              (i.val : ℝ) ≤ (L : ℝ) - 1)
          have hj : (j.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : j.val + 1 ≤ L := j.isLt
            exact_mod_cast (by linarith [show (j.val : ℝ) + 1 ≤ (L : ℝ) by exact_mod_cast this] :
              (j.val : ℝ) ≤ (L : ℝ) - 1)
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
      _ = (∑ i : Fin L, ∑ j : Fin L, P i j) * ((L : ℝ) - 1) := by
          simp_rw [← Finset.sum_mul]
      _ = (L : ℝ) - 1 := by rw [hP.2, one_mul]

/-- Sharp range bounds for GLCM Homogeneity: $\frac{1}{L} \le \mathrm{Hom}(P) \le 1$. -/
theorem glcmHomogeneity_bounds {L : ℕ} [NeZero L] {P : Fin L → Fin L → ℝ}
    (hP : IsNormalizedGLCM P) :
    (1 : ℝ) / (L : ℝ) ≤ glcmHomogeneity P ∧ glcmHomogeneity P ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  constructor
  · calc (1 : ℝ) / (L : ℝ)
        = (∑ i : Fin L, ∑ j : Fin L, P i j) / (L : ℝ) := by rw [hP.2]
      _ = ∑ i : Fin L, ∑ j : Fin L, P i j / (L : ℝ) := by simp_rw [Finset.sum_div]
      _ ≤ glcmHomogeneity P := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine div_le_div_of_nonneg_left (hP.1 i j) (by positivity) ?_
          have hi : (i.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : (i.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast i.isLt
            linarith
          have hj : (j.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : (j.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.isLt
            linarith
          have habs : |(i.val : ℝ) - (j.val : ℝ)| ≤ (L : ℝ) - 1 := by
            rw [abs_le]
            have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
            have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
          linarith
  · calc glcmHomogeneity P
        ≤ ∑ i : Fin L, ∑ j : Fin L, P i j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact div_le_self (hP.1 i j) (by linarith [abs_nonneg ((i.val : ℝ) - (j.val : ℝ))])
      _ = 1 := hP.2

/-- Sharp range bounds for GLCM Contrast: $0 \le \mathrm{Con}(P) \le (L - 1)^2$. -/
theorem glcmContrast_bounds {L : ℕ} [NeZero L] {P : Fin L → Fin L → ℝ}
    (hP : IsNormalizedGLCM P) :
    0 ≤ glcmContrast P ∧ glcmContrast P ≤ ((L : ℝ) - 1) ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (hP.1 i j)
  · calc glcmContrast P
        ≤ ∑ i : Fin L, ∑ j : Fin L, ((L : ℝ) - 1) ^ 2 * P i j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (hP.1 i j)
          have hi : (i.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : (i.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast i.isLt
            linarith
          have hj : (j.val : ℝ) ≤ (L : ℝ) - 1 := by
            have : (j.val : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.isLt
            linarith
          have habs : |(i.val : ℝ) - (j.val : ℝ)| ≤ (L : ℝ) - 1 := by
            rw [abs_le]
            have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
            have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
          rw [← sq_abs]
          nlinarith [abs_nonneg ((i.val : ℝ) - (j.val : ℝ))]
      _ = ((L : ℝ) - 1) ^ 2 * ∑ i : Fin L, ∑ j : Fin L, P i j := by
          simp_rw [← Finset.mul_sum]
      _ = ((L : ℝ) - 1) ^ 2 := by rw [hP.2, mul_one]

/-- Sharp range bounds for GLCM Energy: $\frac{1}{L^2} \le \mathrm{Energy}(P) \le 1$. -/
theorem glcmEnergy_bounds {L : ℕ} [NeZero L] {P : Fin L → Fin L → ℝ}
    (hP : IsNormalizedGLCM P) :
    (1 : ℝ) / (L : ℝ) ^ 2 ≤ glcmEnergy P ∧ glcmEnergy P ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin L))
      (fun p ↦ (1 : ℝ)) (fun p ↦ P p.1 p.2)
    have hsum1 : ∑ p : Fin L × Fin L, P p.1 p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      exact hP.2
    have hsumsq : ∑ p : Fin L × Fin L, P p.1 p.2 ^ 2 = glcmEnergy P := by
      rw [Fintype.sum_prod_type]
      rfl
    have hcard : ∑ _p : Fin L × Fin L, (1 : ℝ) = (L : ℝ) ^ 2 := by
      simp [Fintype.card_prod, sq]
    simp only [one_mul, hsum1, one_pow, hsumsq, hcard] at hcs
    exact (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr (by linarith)
  · have hle1 : ∀ i j : Fin L, P i j ≤ 1 := by
      intro i j
      have h1 : P i j ≤ ∑ j' : Fin L, P i j' :=
        Finset.single_le_sum (fun j' _ ↦ hP.1 i j') (Finset.mem_univ j)
      have h2 : ∑ j' : Fin L, P i j' ≤ ∑ i' : Fin L, ∑ j' : Fin L, P i' j' :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hP.1 i' j')
          (Finset.mem_univ i)
      linarith [hP.2]
    calc glcmEnergy P
        ≤ ∑ i : Fin L, ∑ j : Fin L, P i j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [hP.1 i j, hle1 i j]
      _ = 1 := hP.2

/-- A normalized GLCM has zero dissimilarity if and only if it is diagonal. -/
theorem glcmDissimilarity_eq_zero_iff {L : ℕ} [NeZero L] {P : Fin L → Fin L → ℝ}
    (hP : IsNormalizedGLCM P) :
    glcmDissimilarity P = 0 ↔ ∀ i j : Fin L, i ≠ j → P i j = 0 := by
  rw [glcmDissimilarity, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.1 i j) (abs_nonneg _))]
  constructor
  · intro h i j hij
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j' _ ↦ mul_nonneg (hP.1 i j') (abs_nonneg _))).mp (h i (Finset.mem_univ i))
      j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hi with hp | habs
    · exact hp
    · exfalso
      have hval : (i.val : ℝ) = (j.val : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp habs)
      exact hij (Fin.ext (by exact_mod_cast hval))
  · intro hdiag i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hdiag i j hij]

/-! ### §6.12 Structural Similarity Index Measure (SSIM) -/

/-- Structural Similarity Index Measure (§6.12, `main.tex:484`):
$\mathrm{SSIM}(x, y) = \frac{(2\mu_x\mu_y + C_1)(2\sigma_{xy} + C_2)}
{(\mu_x^2 + \mu_y^2 + C_1)(\sigma_x^2 + \sigma_y^2 + C_2)}$. -/
noncomputable def ssim (μx μy vx vy cxy C₁ C₂ : ℝ) : ℝ :=
  ((2 * μx * μy + C₁) * (2 * cxy + C₂)) / ((μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂))

/-- Sample SSIM between two length-$n$ real pixel vectors. -/
noncomputable def imageSSIM {n : ℕ} (X Y : Fin n → ℝ) (C₁ C₂ : ℝ) : ℝ :=
  ssim (sampleMean X) (sampleMean Y)
    (sampleVarSum X / n) (sampleVarSum Y / n) (sampleCovSum X Y / n) C₁ C₂

/-- Evaluation equation for `ssim`. -/
theorem ssim_eq (μx μy vx vy cxy C₁ C₂ : ℝ) :
    ssim μx μy vx vy cxy C₁ C₂ =
      ((2 * μx * μy + C₁) * (2 * cxy + C₂)) / ((μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂)) := by rfl

/-- Evaluation equation for `imageSSIM`. -/
theorem imageSSIM_eq {n : ℕ} (X Y : Fin n → ℝ) (C₁ C₂ : ℝ) :
    imageSSIM X Y C₁ C₂ =
      ssim (sampleMean X) (sampleMean Y)
        (sampleVarSum X / n) (sampleVarSum Y / n) (sampleCovSum X Y / n) C₁ C₂ := by rfl

/-- Symmetry of SSIM: $\mathrm{SSIM}(x, y) = \mathrm{SSIM}(y, x)$. -/
theorem ssim_symm (μx μy vx vy cxy C₁ C₂ : ℝ) :
    ssim μx μy vx vy cxy C₁ C₂ = ssim μy μx vy vx cxy C₁ C₂ := by
  simp only [ssim]
  ring

/-- Perfect self-similarity: $\mathrm{SSIM}(x, x) = 1$ whenever the denominators are positive
(§6.12, `main.tex:487`, Table 7). -/
theorem ssim_self {μ v C₁ C₂ : ℝ} (h1 : 0 < 2 * μ ^ 2 + C₁) (h2 : 0 < 2 * v + C₂) :
    ssim μ μ v v v C₁ C₂ = 1 := by
  rw [ssim]
  have hden : (μ ^ 2 + μ ^ 2 + C₁) * (v + v + C₂) ≠ 0 := by nlinarith
  rw [div_eq_one_iff_eq hden]
  ring

/-- Sample SSIM of any image with itself equals $1$ (matching Table 7 `SSIM (O-D) = 1.000`). -/
theorem imageSSIM_self {n : ℕ} (X : Fin n → ℝ) {C₁ C₂ : ℝ} (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    imageSSIM X X C₁ C₂ = 1 := by
  have hcov : sampleCovSum X X = sampleVarSum X := by
    simp only [sampleCovSum, sampleVarSum]
    refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [imageSSIM, hcov]
  exact ssim_self (by nlinarith [sq_nonneg (sampleMean X)])
    (by have hv : 0 ≤ sampleVarSum X / n := div_nonneg (sampleVarSum_nonneg X) (Nat.cast_nonneg _)
        linarith)

/-- True sharp bound on SSIM for nonnegative means and valid covariance $c_{xy}^2 \le v_x v_y$:
$-1 \le \mathrm{SSIM}(x, y) \le 1$ (see `Cryptanalysis` for negative values refuting $[0, 1]$). -/
theorem abs_ssim_le_one {μx μy vx vy cxy C₁ C₂ : ℝ}
    (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hcs : cxy ^ 2 ≤ vx * vy) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    |ssim μx μy vx vy cxy C₁ C₂| ≤ 1 := by
  have hd1 : 0 < μx ^ 2 + μy ^ 2 + C₁ := by nlinarith
  have hd2 : 0 < vx + vy + C₂ := by linarith
  have hden : 0 < (μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂) := mul_pos hd1 hd2
  have h1_nonneg : 0 ≤ 2 * μx * μy + C₁ := by nlinarith
  have h1_le : 2 * μx * μy + C₁ ≤ μx ^ 2 + μy ^ 2 + C₁ := by nlinarith [sq_nonneg (μx - μy)]
  have h2_abs : |2 * cxy + C₂| ≤ vx + vy + C₂ := by
    have h2cxy : 2 * |cxy| ≤ vx + vy := by
      have hsq : (2 * |cxy|) ^ 2 ≤ (vx + vy) ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (vx - vy)]
      nlinarith [abs_nonneg cxy]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le cxy]
    · linarith [le_abs_self cxy]
  rw [ssim, abs_div, abs_of_pos hden, div_le_one hden, abs_mul, abs_of_nonneg h1_nonneg]
  exact mul_le_mul h1_le h2_abs (abs_nonneg _) hd1.le

/-- Sample SSIM between any two nonnegative pixel vectors lies in $[-1, 1]$. -/
theorem abs_imageSSIM_le_one {n : ℕ} {X Y : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) {C₁ C₂ : ℝ} (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    |imageSSIM X Y C₁ C₂| ≤ 1 := by
  refine abs_ssim_le_one
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ hX i) (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ hY i) (Nat.cast_nonneg _))
    (div_nonneg (sampleVarSum_nonneg X) (Nat.cast_nonneg _))
    (div_nonneg (sampleVarSum_nonneg Y) (Nat.cast_nonneg _))
    ?_ hC1 hC2
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sampleCovSum_sq_le X Y) (sq_nonneg _)

end Papers.arxiv_2603_13472
