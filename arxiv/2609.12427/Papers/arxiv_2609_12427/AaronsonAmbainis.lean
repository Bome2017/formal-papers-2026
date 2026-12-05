module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_12427.MainResults

/-!
# Application to the Aaronson–Ambainis Conjecture for Level-Constant Coefficient Magnitudes

Polynomial coordinate-influence lower bounds for bounded low-degree functions on the Hamming cube
whose Walsh–Fourier coefficients have constant magnitude within each homogeneous degree level,
formalizing Section 1 (`lines 142–167`, `\label{cor:AA}`) and Section 3 (`lines 652–686`,
`\label{sec:AA}`) of Paata Ivanisvili, *"Polynomial growth of Bohnenblust--Hille constants on the
Hamming cube"* (`arXiv:2609.12427v1`, https://arxiv.org/abs/2609.12427), in Lean with standard
axioms.

For any real-valued function $f : (\iota \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at
most $m \ge 1$ satisfying $|\widehat{f}(S)| = a_{|S|}$ on every subset $|S| \le m$, each coordinate
$i \in \iota$ has influence $\mathrm{Inf}_i(f) = \frac{1}{|\iota|} \sum_{r = 1}^m r W^r[f]$, while
the homogeneous level norm satisfies $\mathcal{S}_r(f)^2 = \binom{|\iota|}{r}^{1/r} W^r[f] \ge
\frac{|\iota|}{r} W^r[f]$. Applying Cauchy–Schwarz across $1 \le r \le m$ and substituting the
weighted Bohnenblust–Hille bound $S_m(f) \le K m^{22}\|f\|_\infty$ yields
$\mathrm{Inf}_i(f) \ge \frac{c}{m^{54}}\,\mathrm{Var}(f)^2$ for every coordinate $i \in \iota$,
where $c = K^{-2} > 0$. We also construct the explicit multi-level family `uniformLevelWalsh` to
witness joint non-vacuity in the high-degree regime $12 \le m \le n$.

## Main declarations

- **Binomial lower bound and level-constant spectral identities**:
  - `Papers.«arxiv-2609.12427».div_pow_le_choose`,
    `Papers.«arxiv-2609.12427».fourierWeight_eq_choose_mul_sq`,
    `Papers.«arxiv-2609.12427».cubeVar_eq_sum_fourierWeight_Icc`,
    `Papers.«arxiv-2609.12427».coordInf_eq_inv_card_mul_sum_mul_fourierWeight`,
    `Papers.«arxiv-2609.12427».div_mul_fourierWeight_le_levelCoeffNorm_sq`.
- **Cauchy–Schwarz variance–influence bound and Aaronson–Ambainis corollary**:
  - `Papers.«arxiv-2609.12427».cubeVar_sq_le_pow_mul_coordInf_mul_weightedSquareFun_sq`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_def`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_pos`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf_of_card_eq`,
    `Papers.«arxiv-2609.12427».exists_aaronson_ambainis_level_const`.
- **Intended-domain multi-level high-degree witness family**:
  - `Papers.«arxiv-2609.12427».uniformLevelWalsh`,
    `Papers.«arxiv-2609.12427».uniformLevelWalsh_def`,
    `Papers.«arxiv-2609.12427».fourierCoeff_uniformLevelWalsh`,
    `Papers.«arxiv-2609.12427».hasFourierDegreeLE_uniformLevelWalsh`,
    `Papers.«arxiv-2609.12427».not_hasFourierDegreeLE_pred_uniformLevelWalsh`,
    `Papers.«arxiv-2609.12427».uniformLevelWalsh_mem_Icc`,
    `Papers.«arxiv-2609.12427».norm_complex_uniformLevelWalsh_eq_one`,
    `Papers.«arxiv-2609.12427».exists_level_magnitudes_uniformLevelWalsh`,
    `Papers.«arxiv-2609.12427».cubeVar_uniformLevelWalsh_pos`,
    `Papers.«arxiv-2609.12427».uniformLevelWalsh_high_degree_benchmark`.

## Source correspondence

- `mainV15.tex`:
  - Section 1 (`lines 142–167`, `\label{cor:AA}`):
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_pos`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf`,
    `Papers.«arxiv-2609.12427».aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf_of_card_eq`,
    `Papers.«arxiv-2609.12427».exists_aaronson_ambainis_level_const`.
  - Section 3 (`lines 661–673`, `\label{sec:AA}`):
    `Papers.«arxiv-2609.12427».div_pow_le_choose`,
    `Papers.«arxiv-2609.12427».fourierWeight_eq_choose_mul_sq`,
    `Papers.«arxiv-2609.12427».cubeVar_eq_sum_fourierWeight_Icc`,
    `Papers.«arxiv-2609.12427».coordInf_eq_inv_card_mul_sum_mul_fourierWeight`,
    `Papers.«arxiv-2609.12427».div_mul_fourierWeight_le_levelCoeffNorm_sq`.
  - Section 3 (`lines 674–686`, Cauchy–Schwarz deduction):
    `Papers.«arxiv-2609.12427».cubeVar_sq_le_pow_mul_coordInf_mul_weightedSquareFun_sq`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

private lemma boolCube_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℂ) :
    @norm ((ι → Bool) → ℂ)
      (@NormedRing.toNorm ((ι → Bool) → ℂ)
        (@Pi.normedRing (ι → Bool) (fun _ ↦ ℂ) instFintypeBoolCube
          (fun _ ↦ NormedField.toNormedCommRing.toNormedRing))) f =
      ‖f‖ := by
  have h : (instFintypeBoolCube : Fintype (ι → Bool)) = Pi.instFintype := Subsingleton.elim _ _
  rw [h]

/-! ### Binomial Lower Bound and Level-Constant Spectral Identities -/

section SpectralIdentities

private lemma pow_le_choose_mul_pow :
    ∀ {n r : ℕ}, r ≤ n → n ^ r ≤ n.choose r * r ^ r
  | _, 0, _ => by simp
  | 0, _ + 1, hrn => by omega
  | m + 1, r + 1, hrn => by
    have hrm : r ≤ m := by omega
    have ih : m ^ r ≤ m.choose r * r ^ r := pow_le_choose_mul_pow hrm
    have hstep : (m + 1) ^ r ≤ m.choose r * (r + 1) ^ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hmul_base : (m + 1) * r ≤ m * (r + 1) := by nlinarith
        have hpow_le : (m + 1) ^ r * r ^ r ≤ m ^ r * (r + 1) ^ r := by
          simpa only [Nat.mul_pow] using Nat.pow_le_pow_left hmul_base r
        have hchain : (m + 1) ^ r * r ^ r ≤ (m.choose r * (r + 1) ^ r) * r ^ r :=
          hpow_le.trans ((Nat.mul_le_mul_right ((r + 1) ^ r) ih).trans_eq (by ring))
        exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hr_pos)
    calc
      (m + 1) ^ (r + 1) = (m + 1) * (m + 1) ^ r := by ring
      _ ≤ (m + 1) * (m.choose r * (r + 1) ^ r) := Nat.mul_le_mul_left (m + 1) hstep
      _ = ((m + 1) * m.choose r) * (r + 1) ^ r := by ring
      _ = ((m + 1).choose (r + 1) * (r + 1)) * (r + 1) ^ r := by
        rw [Nat.add_one_mul_choose_eq]
      _ = (m + 1).choose (r + 1) * (r + 1) ^ (r + 1) := by ring

/-- Elementary binomial lower bound $(n / r)^r \le \binom{n}{r}$ for integers $1 \le r \le n$. -/
theorem div_pow_le_choose {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((n : ℝ) / (r : ℝ)) ^ r ≤ (n.choose r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)]
  exact_mod_cast pow_le_choose_mul_pow hrn

/-- When $|\widehat{f}(S)| = c$ for every subset $S \subseteq \iota$ of size $r$, the degree-$r$
Fourier weight equals $\binom{|\iota|}{r} c^2$. -/
theorem fourierWeight_eq_choose_mul_sq {ι : Type*} [Fintype ι] {r : ℕ} {f : (ι → Bool) → ℝ}
    {c : ℝ} (hc : ∀ S : Finset ι, S.card = r → |fourierCoeff f S| = c) :
    fourierWeight r f = ((Fintype.card ι).choose r : ℝ) * c ^ 2 := by
  rw [fourierWeight_def]
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard r, fourierCoeff f S ^ 2 = c ^ 2 :=
    fun S hS ↦ by rw [← sq_abs, hc S (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]

/-- For a real-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier
degree at most $m$, the variance equals $\sum_{r = 1}^m W^r[f]$. -/
theorem cubeVar_eq_sum_fourierWeight_Icc {ι : Type*} [Fintype ι] {m : ℕ}
    {f : (ι → Bool) → ℝ} (hf : HasFourierDegreeLE m f) :
    cubeVar f = ∑ r ∈ Finset.Icc 1 m, fourierWeight r f := by
  rw [cubeVar_eq_sum_fourierWeight]
  rcases le_or_gt m (Fintype.card ι) with hmn | hnm
  · symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun r hr hnot ↦ ?_
    have hmr : m < r := by
      simp only [Finset.mem_Icc] at hr hnot
      omega
    rw [fourierWeight_def]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hScard : m < S.card := (Finset.mem_powersetCard.mp hS).2 ▸ hmr
    rw [hasFourierDegreeLE_iff.mp hf S hScard, sq, zero_mul]
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnm.le) fun r hr hnot ↦ ?_
    have hnr : Fintype.card ι < r := by
      simp only [Finset.mem_Icc] at hr hnot
      omega
    have hemp : (Finset.univ : Finset ι).powersetCard r = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hnr)
    rw [fourierWeight_def, hemp, Finset.sum_empty]

private lemma card_powersetCard_filter_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {r : ℕ} (hr1 : 1 ≤ r) :
    (((Finset.univ : Finset ι).powersetCard r).filter (fun S ↦ i ∈ S)).card =
      (Fintype.card ι - 1).choose (r - 1) := by
  have hbij : (((Finset.univ : Finset ι).powersetCard r).filter (fun S ↦ i ∈ S)).card =
      (((Finset.univ : Finset ι).erase i).powersetCard (r - 1)).card := by
    refine Finset.card_bij' (fun S _ ↦ S.erase i) (fun T _ ↦ insert i T) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSc, hiS⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hiS, (Finset.mem_powersetCard.mp hSc).2]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hiT : i ∉ T := fun hmem ↦ (Finset.mem_erase.mp (hTsub hmem)).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i T⟩
      rw [Finset.card_insert_of_notMem hiT, hTcard]
      omega
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.mp hS).2
    · intro T hT
      have hiT : i ∉ T := fun hmem ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hmem)).1 rfl
      exact Finset.erase_insert hiT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

private lemma mul_choose_pred_eq {n r : ℕ} (hn1 : 1 ≤ n) (hr1 : 1 ≤ r) :
    n * (n - 1).choose (r - 1) = r * n.choose r := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn1
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
  simpa [mul_comm] using Nat.add_one_mul_choose_eq n' r'

/-- When $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ has Walsh–Fourier degree at most $m$ and
$|\widehat{f}(S)| = a_{|S|}$ for every $|S| \le m$, every coordinate $i \in \iota$ satisfies the
symmetric influence identity
$\mathrm{Inf}_i(f) = \frac{1}{|\iota|} \sum_{r = 1}^m r\,W^r[f]$. -/
theorem coordInf_eq_inv_card_mul_sum_mul_fourierWeight {ι : Type*} [Fintype ι]
    {m : ℕ} {f : (ι → Bool) → ℝ} (hf : HasFourierDegreeLE m f) {a : ℕ → ℝ}
    (hcoeff : ∀ S : Finset ι, S.card ≤ m → |fourierCoeff f S| = a S.card) (i : ι) :
    coordInf i f =
      ((Fintype.card ι : ℝ))⁻¹ * ∑ r ∈ Finset.Icc 1 m, (r : ℝ) * fourierWeight r f := by
  classical
  let n := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨i⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [coordInf_eq_sum_fourierCoeff_sq i f]
  have htrunc : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S), fourierCoeff f S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ m),
        fourierCoeff f S ^ 2 := by
    symm
    refine Finset.sum_subset (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ S,
      (Finset.mem_filter.mp hS).2.1⟩) fun S hS hnot ↦ ?_
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    have hgt : m < S.card := lt_of_not_ge fun hle ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS, hle⟩)
    rw [hasFourierDegreeLE_iff.mp hf S hgt, sq, zero_mul]
  rw [htrunc, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 m) (g := Finset.card)
    (fun S hS ↦ by
      rcases (Finset.mem_filter.mp hS).2 with ⟨hiS, hle⟩
      exact Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr ⟨i, hiS⟩, hle⟩)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrm⟩
  have hfiber_set : (Finset.univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ m)).filter
        (fun S ↦ S.card = r) =
      ((Finset.univ : Finset ι).powersetCard r).filter (fun S ↦ i ∈ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1 ▸ hrm⟩, h.1⟩⟩
  have hterm_sq : ∀ S ∈ ((Finset.univ : Finset ι).powersetCard r).filter (fun S ↦ i ∈ S),
      fourierCoeff f S ^ 2 = a r ^ 2 := fun S hS ↦ by
    have hScard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [← sq_abs, hcoeff S (hScard ▸ hrm), hScard]
  have hfw : fourierWeight r f = (n.choose r : ℝ) * a r ^ 2 :=
    fourierWeight_eq_choose_mul_sq fun S hS ↦ by rw [hcoeff S (hS ▸ hrm), hS]
  have hchoose_id : ((n - 1).choose (r - 1) : ℝ) = ((n : ℝ))⁻¹ * ((r : ℝ) * (n.choose r : ℝ)) := by
    have hnat : (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) = (r : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast mul_choose_pred_eq hn1 hr1
    calc
      ((n - 1).choose (r - 1) : ℝ) = ((n : ℝ))⁻¹ * ((n : ℝ) * ((n - 1).choose (r - 1) : ℝ)) := by
        field_simp [hn_pos.ne']
      _ = ((n : ℝ))⁻¹ * ((r : ℝ) * (n.choose r : ℝ)) := by rw [hnat]
  rw [hfiber_set, Finset.sum_congr rfl hterm_sq, Finset.sum_const,
    card_powersetCard_filter_mem i hr1, nsmul_eq_mul, hchoose_id, hfw]
  ring

/-- Lower bound $\frac{|\iota|}{r}\,W^r[f] \le \mathcal{S}_r(f)^2$ for $r \ge 1$ whenever
$|\widehat{f}(S)| = c \ge 0$ on all subsets $S \subseteq \iota$ of size $r$. -/
theorem div_mul_fourierWeight_le_levelCoeffNorm_sq {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    {f : (ι → Bool) → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ S : Finset ι, S.card = r → |fourierCoeff f S| = c) :
    ((Fintype.card ι : ℝ) / (r : ℝ)) * fourierWeight r f ≤
      levelCoeffNorm r (fun x ↦ (f x : ℂ)) ^ 2 := by
  let n := Fintype.card ι
  let fC : (ι → Bool) → ℂ := fun x ↦ (f x : ℂ)
  rcases lt_or_ge n r with hnr | hrn
  · have hch0 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hnr
    rw [fourierWeight_eq_choose_mul_sq hc, show (Fintype.card ι).choose r = 0 from hch0,
      Nat.cast_zero, zero_mul, mul_zero]
    exact sq_nonneg _
  · have hq_pos : 0 < bhExponent r := bhExponent_pos hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
    have hlvl : levelCoeffNorm r fC = (n.choose r : ℝ) ^ (1 / bhExponent r) * c := by
      have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard r,
          ‖fourierCoeffC fC S‖ ^ bhExponent r = c ^ bhExponent r := fun S hS ↦ by
        rw [fourierCoeffC_ofReal, Complex.norm_real, Real.norm_eq_abs,
          hc S (Finset.mem_powersetCard.mp hS).2]
      rw [levelCoeffNorm_def, Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
        Real.mul_rpow hch_pos.le (Real.rpow_nonneg hc0 _),
        ← Real.rpow_mul hc0, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hlvl_sq : levelCoeffNorm r fC ^ 2 =
        (n.choose r : ℝ) ^ (1 / (r : ℝ)) * fourierWeight r f := by
      have hexp : ((n.choose r : ℝ) ^ (1 / bhExponent r)) ^ 2 =
          (n.choose r : ℝ) ^ (1 / (r : ℝ)) * (n.choose r : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hch_pos.le, Nat.cast_ofNat,
          one_div_mul_eq_div, two_div_bhExponent hr, Real.rpow_add hch_pos, Real.rpow_one,
          mul_comm]
      rw [hlvl, mul_pow, hexp, mul_assoc, fourierWeight_eq_choose_mul_sq hc]
    have hdiv_le : (n : ℝ) / (r : ℝ) ≤ (n.choose r : ℝ) ^ (1 / (r : ℝ)) := by
      have hbase_nn : 0 ≤ (n : ℝ) / (r : ℝ) := by positivity
      have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn r) (div_pow_le_choose hr hrn)
        (by positivity : 0 ≤ 1 / (r : ℝ))
      rwa [← Real.rpow_natCast _ r, ← Real.rpow_mul hbase_nn, mul_one_div_cancel hr_pos.ne',
        Real.rpow_one] at hrpow
    rw [hlvl_sq]
    exact mul_le_mul_of_nonneg_right hdiv_le (fourierWeight_nonneg r f)

end SpectralIdentities

/-! ### Cauchy–Schwarz Variance–Influence Bound and Aaronson–Ambainis Corollary -/

section AaronsonAmbainisBound

/-- Cauchy–Schwarz inequality bounding $\mathrm{Var}(f)^2 \le m^{10}\,\mathrm{Inf}_i(f)\,S_m(f)^2$
for any real-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree
at most $m \ge 1$ with level-constant coefficient magnitudes $|\widehat{f}(S)| = a_{|S|}$. -/
theorem cubeVar_sq_le_pow_mul_coordInf_mul_weightedSquareFun_sq {ι : Type*}
    [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {f : (ι → Bool) → ℝ} (hf : HasFourierDegreeLE m f)
    {a : ℕ → ℝ} (ha : ∀ r ≤ m, 0 ≤ a r)
    (hcoeff : ∀ S : Finset ι, S.card ≤ m → |fourierCoeff f S| = a S.card) (i : ι) :
    cubeVar f ^ 2 ≤
      (m : ℝ) ^ 10 * coordInf i f * weightedSquareFun m (fun x ↦ (f x : ℂ)) ^ 2 := by
  let n := Fintype.card ι
  let fC : (ι → Bool) → ℂ := fun x ↦ (f x : ℂ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)))
  have hcs_var : cubeVar f ≤
      Real.sqrt (∑ r ∈ Finset.Icc 1 m, (r : ℝ) * fourierWeight r f) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 m, fourierWeight r f / (r : ℝ)) := by
    rw [cubeVar_eq_sum_fourierWeight_Icc hf]
    have hsplit : ∑ r ∈ Finset.Icc 1 m, fourierWeight r f =
        ∑ r ∈ Finset.Icc 1 m,
          Real.sqrt ((r : ℝ) * fourierWeight r f) *
            Real.sqrt (fourierWeight r f / (r : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_pos : (0 : ℝ) < (r : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by linarith [(Finset.mem_Icc.mp hr).1]))
      have hfw_nn : 0 ≤ fourierWeight r f := fourierWeight_nonneg r f
      rw [← Real.sqrt_mul (by positivity),
        show (r : ℝ) * fourierWeight r f * (fourierWeight r f / (r : ℝ)) =
          fourierWeight r f ^ 2 by field_simp [hr_pos.ne'],
        Real.sqrt_sq hfw_nn]
    rw [hsplit]
    refine (Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 m)
      (fun r ↦ Real.sqrt ((r : ℝ) * fourierWeight r f))
      (fun r ↦ Real.sqrt (fourierWeight r f / (r : ℝ)))).trans_eq ?_
    congr 2 <;> refine Finset.sum_congr rfl fun r _ ↦
      Real.sq_sqrt (by have := fourierWeight_nonneg r f; positivity)
  have hcs_sq : cubeVar f ^ 2 ≤
      (∑ r ∈ Finset.Icc 1 m, (r : ℝ) * fourierWeight r f) *
        (∑ r ∈ Finset.Icc 1 m, fourierWeight r f / (r : ℝ)) := by
    refine (pow_le_pow_left₀ (cubeVar_nonneg f) hcs_var 2).trans_eq ?_
    rw [mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦ by have := fourierWeight_nonneg r f; positivity),
      Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦ by have := fourierWeight_nonneg r f; positivity)]
  have hsum1 : ∑ r ∈ Finset.Icc 1 m, (r : ℝ) * fourierWeight r f = (n : ℝ) * coordInf i f := by
    have hinf := coordInf_eq_inv_card_mul_sum_mul_fourierWeight hf hcoeff i
    change coordInf i f = ((n : ℝ))⁻¹ * ∑ r ∈ Finset.Icc 1 m, (r : ℝ) * fourierWeight r f at hinf
    rw [hinf, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hsum2 : ∑ r ∈ Finset.Icc 1 m, fourierWeight r f / (r : ℝ) ≤
      ((n : ℝ))⁻¹ * ((m : ℝ) ^ 10 * weightedSquareFun m fC ^ 2) := by
    rw [weightedSquareFun_sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrm⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hlvl := div_mul_fourierWeight_le_levelCoeffNorm_sq hr1 (ha r hrm)
      (fun S hS ↦ by rw [hcoeff S (hS ▸ hrm), hS])
    have hstep1 : fourierWeight r f / (r : ℝ) ≤ ((n : ℝ))⁻¹ * levelCoeffNorm r fC ^ 2 := by
      calc
        fourierWeight r f / (r : ℝ) = ((n : ℝ))⁻¹ * (((n : ℝ) / (r : ℝ)) * fourierWeight r f) := by
          field_simp [hn_pos.ne']
        _ ≤ ((n : ℝ))⁻¹ * levelCoeffNorm r fC ^ 2 :=
          mul_le_mul_of_nonneg_left hlvl (by positivity)
    have hpow_le : (r : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 :=
      pow_le_pow_left₀ hr_pos.le (Nat.cast_le.mpr hrm) 10
    have hstep2 : levelCoeffNorm r fC ^ 2 ≤
        (m : ℝ) ^ 10 * (levelCoeffNorm r fC ^ 2 / (r : ℝ) ^ 10) := by
      calc
        levelCoeffNorm r fC ^ 2 =
            (r : ℝ) ^ 10 * (levelCoeffNorm r fC ^ 2 / (r : ℝ) ^ 10) := by
          field_simp [hr_pos.ne']
        _ ≤ (m : ℝ) ^ 10 * (levelCoeffNorm r fC ^ 2 / (r : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  refine hcs_sq.trans ?_
  rw [hsum1]
  refine (mul_le_mul_of_nonneg_left hsum2
    (mul_nonneg hn_pos.le (coordInf_nonneg i f))).trans_eq ?_
  have hm10_pos : 0 < (m : ℝ) ^ 10 := pow_pos hm_pos 10
  field_simp [hn_pos.ne', hm10_pos.ne']
  rfl

/-- Dimension- and degree-independent positive constant
$c := \mathrm{weightedBhConst}^{-2} > 0$ in the level-constant Aaronson–Ambainis coordinate
influence lower bound. -/
def aaronsonAmbainisConst : ℝ :=
  weightedBhConst⁻¹ ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».aaronsonAmbainisConst`. -/
lemma aaronsonAmbainisConst_def : aaronsonAmbainisConst = weightedBhConst⁻¹ ^ 2 := rfl

/-- Strict positivity $0 < \mathrm{aaronsonAmbainisConst}$ of
`Papers.«arxiv-2609.12427».aaronsonAmbainisConst`. -/
theorem aaronsonAmbainisConst_pos : 0 < aaronsonAmbainisConst := by
  rw [aaronsonAmbainisConst_def]
  have hpos : 0 < weightedBhConst := weightedBhConst_pos
  positivity

/-- Coordinate-influence lower bound $\frac{c}{m^{54}}\,\mathrm{Var}(f)^2 \le \mathrm{Inf}_i(f)$
for every coordinate $i \in \iota$ and every real-valued function
$f : (\iota \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree at most $m \ge 1$ whose Fourier
coefficients satisfy $|\widehat{f}(S)| = a_{|S|}$ for all $|S| \le m$. -/
theorem aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf {ι : Type*}
    [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {f : (ι → Bool) → ℝ} (hf : HasFourierDegreeLE m f)
    (hbnd : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (hlevel : ∃ a : ℕ → ℝ, (∀ r ≤ m, 0 ≤ a r) ∧
      ∀ S : Finset ι, S.card ≤ m → |fourierCoeff f S| = a S.card)
    (i : ι) :
    (aaronsonAmbainisConst / (m : ℝ) ^ 54) * cubeVar f ^ 2 ≤ coordInf i f := by
  rcases hlevel with ⟨a, ha, hcoeff⟩
  let fC : (ι → Bool) → ℂ := fun x ↦ (f x : ℂ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hK_pos : 0 < weightedBhConst := weightedBhConst_pos
  have hfC_deg : HasFourierDegreeLEC m fC := by
    rw [hasFourierDegreeLEC_iff]
    intro S hS
    rw [fourierCoeffC_ofReal, hasFourierDegreeLE_iff.mp hf S hS, Complex.ofReal_zero]
  have hfC_norm : ‖fC‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (hbnd x)
  have hS_le : weightedSquareFun m fC ≤ weightedBhConst * (m : ℝ) ^ 22 :=
    (weightedSquareFun_le_weightedBhConst_mul_pow hm hfC_deg).trans
      ((mul_le_mul_of_nonneg_left hfC_norm (by positivity)).trans_eq (mul_one _))
  have hS_sq : weightedSquareFun m fC ^ 2 ≤ weightedBhConst ^ 2 * (m : ℝ) ^ 44 :=
    (pow_le_pow_left₀ (weightedSquareFun_nonneg m fC) hS_le 2).trans_eq (by ring)
  have hvar_sq : cubeVar f ^ 2 ≤ (weightedBhConst ^ 2 * (m : ℝ) ^ 54) * coordInf i f := by
    refine (cubeVar_sq_le_pow_mul_coordInf_mul_weightedSquareFun_sq
      hm hf ha hcoeff i).trans ?_
    refine (mul_le_mul_of_nonneg_left hS_sq
      (mul_nonneg (by positivity) (coordInf_nonneg i f))).trans_eq ?_
    ring
  have hc_pos : 0 ≤ aaronsonAmbainisConst / (m : ℝ) ^ 54 := by
    have := aaronsonAmbainisConst_pos
    positivity
  refine (mul_le_mul_of_nonneg_left hvar_sq hc_pos).trans_eq ?_
  rw [aaronsonAmbainisConst_def]
  field_simp [hK_pos.ne', hm_pos.ne']

/-- Formulation of the level-constant Aaronson–Ambainis coordinate influence bound directly in terms
of equal coefficient magnitudes $|\widehat{f}(S)| = |\widehat{f}(T)|$ whenever $|S| = |T| \le m$. -/
theorem aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf_of_card_eq
    {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {f : (ι → Bool) → ℝ}
    (hf : HasFourierDegreeLE m f) (hbnd : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (hconst : ∀ S T : Finset ι, S.card ≤ m → S.card = T.card →
      |fourierCoeff f S| = |fourierCoeff f T|)
    (i : ι) :
    (aaronsonAmbainisConst / (m : ℝ) ^ 54) * cubeVar f ^ 2 ≤ coordInf i f := by
  let a : ℕ → ℝ := fun r ↦
    if h : ((Finset.univ : Finset ι).powersetCard r).Nonempty then
      |fourierCoeff f h.choose|
    else 0
  refine aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf hm hf hbnd ⟨a, ?_, ?_⟩ i
  · rintro r -
    dsimp [a]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  · intro S hSm
    have hmem : S ∈ (Finset.univ : Finset ι).powersetCard S.card :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    have hne : ((Finset.univ : Finset ι).powersetCard S.card).Nonempty := ⟨S, hmem⟩
    have hcard : hne.choose.card = S.card :=
      (Finset.mem_powersetCard.mp hne.choose_spec).2
    dsimp [a]
    rw [dite_eq_left hne]
    exact hconst S hne.choose hSm hcard.symm

/-- Existence of an absolute constant $c > 0$ such that for all integers $1 \le m \le n$, every
real-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to [-1, 1]$ of Walsh–Fourier degree
at most $m$ with level-constant coefficient magnitudes $|\widehat{f}(S)| = a_{|S|}$ ($|S| \le m$),
and every coordinate $i \in \mathrm{Fin}\,n$,
$\frac{c}{m^{54}}\,\mathrm{Var}(f)^2 \le \mathrm{Inf}_i(f)$. -/
theorem exists_aaronson_ambainis_level_const :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
        ∀ {f : (Fin n → Bool) → ℝ}, HasFourierDegreeLE m f →
          (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) →
          (∃ a : ℕ → ℝ, (∀ r ≤ m, 0 ≤ a r) ∧
            ∀ S : Finset (Fin n), S.card ≤ m → |fourierCoeff f S| = a S.card) →
          ∀ i : Fin n, (c / (m : ℝ) ^ 54) * cubeVar f ^ 2 ≤ coordInf i f := by
  refine ⟨aaronsonAmbainisConst, aaronsonAmbainisConst_pos, ?_⟩
  rintro m n hm - f hf hbnd hlevel i
  exact aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf hm hf hbnd hlevel i

end AaronsonAmbainisBound

/-! ### Multi-Level High-Degree Witness Family (`uniformLevelWalsh`) -/

section NonVacuityWitness

/-- Normalized multi-level symmetric Walsh polynomial
$f_m(x) := \frac{1}{m} \sum_{r = 1}^m \frac{1}{\binom{|\iota|}{r}} \sum_{|S| = r} \chi_S(x)$,
having exact Walsh–Fourier degree $m$, range in $[-1, 1]$, supremum norm $1$, positive variance,
and constant nonzero Fourier magnitude on each degree level $1 \le r \le m$. -/
def uniformLevelWalsh {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m,
    (1 / ((Fintype.card ι).choose r : ℝ)) *
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».uniformLevelWalsh`. -/
lemma uniformLevelWalsh_def {ι : Type*} [Fintype ι] (m : ℕ) (x : ι → Bool) :
    uniformLevelWalsh m x =
      (1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m,
        (1 / ((Fintype.card ι).choose r : ℝ)) *
          ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x := rfl

/-- Exact Walsh–Fourier coefficients of `Papers.«arxiv-2609.12427».uniformLevelWalsh`. -/
theorem fourierCoeff_uniformLevelWalsh {ι : Type*} [Fintype ι] {m : ℕ} (S : Finset ι) :
    fourierCoeff (uniformLevelWalsh (ι := ι) m) S =
      if 1 ≤ S.card ∧ S.card ≤ m then
        (1 / (m : ℝ)) * (1 / ((Fintype.card ι).choose S.card : ℝ))
      else 0 := by
  classical
  rw [show uniformLevelWalsh (ι := ι) m = fun x ↦
      (1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m,
        (1 / ((Fintype.card ι).choose r : ℝ)) *
          ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar T x from
      funext (uniformLevelWalsh_def m),
    fourierCoeff_smul, fourierCoeff_sum]
  have hinner : ∀ r ∈ Finset.Icc 1 m,
      fourierCoeff (fun x ↦ (1 / ((Fintype.card ι).choose r : ℝ)) *
        ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar T x) S =
      if S.card = r then 1 / ((Fintype.card ι).choose r : ℝ) else 0 := fun r _ ↦ by
    rw [fourierCoeff_smul, fourierCoeff_sum]
    simp_rw [fourierCoeff_walshChar]
    by_cases hcard : S.card = r
    · have hmem : S ∈ Finset.powersetCard r (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩
      rw [ite_eq_left hcard, Finset.sum_eq_single S (fun T _ hTS ↦ ite_eq_right hTS)
        (fun hnot ↦ absurd hmem hnot), ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hcard, Finset.sum_eq_zero fun T hT ↦ ite_eq_right fun (hTS : T = S) ↦
        hcard (hTS ▸ (Finset.mem_powersetCard.mp hT).2), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hS
  · rw [Finset.sum_eq_single S.card (fun r _ hrS ↦ ite_eq_right (Ne.symm hrS))
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr hS) hnot), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun (hcard : S.card = r) ↦
      hS (hcard ▸ Finset.mem_Icc.mp hr), mul_zero]

/-- `Papers.«arxiv-2609.12427».uniformLevelWalsh m` has Walsh–Fourier degree at most $m$. -/
theorem hasFourierDegreeLE_uniformLevelWalsh {ι : Type*} [Fintype ι] (m : ℕ) :
    HasFourierDegreeLE m (uniformLevelWalsh (ι := ι) m) := by
  rw [hasFourierDegreeLE_iff]
  intro S hS
  rw [fourierCoeff_uniformLevelWalsh, ite_eq_right (fun h ↦ not_le_of_gt hS h.2)]

/-- When $1 \le m \le |\iota|$, `Papers.«arxiv-2609.12427».uniformLevelWalsh m` does not have
Walsh–Fourier degree at most $m - 1$, witnessing exact degree $m$. -/
theorem not_hasFourierDegreeLE_pred_uniformLevelWalsh {ι : Type*} [Fintype ι] {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι) :
    ¬ HasFourierDegreeLE (m - 1) (uniformLevelWalsh (ι := ι) m) := by
  have hne : ((Finset.univ : Finset ι).powersetCard m).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos hmn)
  rcases hne with ⟨S, hS⟩
  have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  intro hdeg
  have hzero : fourierCoeff (uniformLevelWalsh (ι := ι) m) S = 0 :=
    hasFourierDegreeLE_iff.mp hdeg S (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hch_pos : (0 : ℝ) < ((Fintype.card ι).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hpos : 0 < fourierCoeff (uniformLevelWalsh (ι := ι) m) S := by
    rw [fourierCoeff_uniformLevelWalsh, hScard, ite_eq_left ⟨hm1, le_rfl⟩]
    positivity
  linarith

/-- For $1 \le m \le |\iota|$, `Papers.«arxiv-2609.12427».uniformLevelWalsh m` maps every hypercube
point into $[-1, 1]$. -/
theorem uniformLevelWalsh_mem_Icc {ι : Type*} [Fintype ι] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ Fintype.card ι) (x : ι → Bool) :
    uniformLevelWalsh m x ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlevel_le : ∀ r ∈ Finset.Icc 1 m,
      |(1 / ((Fintype.card ι).choose r : ℝ)) *
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x| ≤ 1 := fun r hr ↦ by
    have hrm : r ≤ Fintype.card ι := (Finset.mem_Icc.mp hr).2.trans hmn
    have hch_pos : (0 : ℝ) < ((Fintype.card ι).choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hrm)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hch_pos)]
    have hsum_abs : |∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x| ≤
        ((Fintype.card ι).choose r : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp_rw [abs_walshChar]
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans_eq
      (one_div_mul_cancel hch_pos.ne')
  rw [uniformLevelWalsh_def, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  have hsum_le : |∑ r ∈ Finset.Icc 1 m,
      (1 / ((Fintype.card ι).choose r : ℝ)) *
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x| ≤ (m : ℝ) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hlevel_le)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (one_div_mul_cancel hm_pos.ne')

/-- For $1 \le m \le |\iota|$, the complexification of `Papers.«arxiv-2609.12427».uniformLevelWalsh
m` has supremum norm exactly $1$. -/
theorem norm_complex_uniformLevelWalsh_eq_one {ι : Type*} [Fintype ι] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ Fintype.card ι) :
    ‖fun x : ι → Bool ↦ (uniformLevelWalsh m x : ℂ)‖ = 1 := by
  let fC : (ι → Bool) → ℂ := fun x ↦ (uniformLevelWalsh m x : ℂ)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr (uniformLevelWalsh_mem_Icc hm1 hmn x)
  · let x₀ : ι → Bool := Function.const ι false
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hx₀ : uniformLevelWalsh m x₀ = 1 := by
      have hterm : ∀ r ∈ Finset.Icc 1 m,
          (1 / ((Fintype.card ι).choose r : ℝ)) *
            ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x₀ = 1 :=
        fun r hr ↦ by
          have hch_pos : (0 : ℝ) < ((Fintype.card ι).choose r : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos ((Finset.mem_Icc.mp hr).2.trans hmn))
          have hw1 : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), walshChar S x₀ = 1 :=
            fun S _ ↦ by simp [walshChar_def, x₀, CommunicationComplexity.boolSign_false]
          rw [Finset.sum_congr rfl hw1, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hch_pos.ne']
      rw [uniformLevelWalsh_def, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one, one_div_mul_cancel hm_pos.ne']
    have hval : ‖fC x₀‖ = 1 := by simp [fC, hx₀]
    rw [← hval]
    exact norm_le_pi_norm fC x₀

/-- `Papers.«arxiv-2609.12427».uniformLevelWalsh m` has level-constant nonnegative Fourier
coefficient magnitudes across all degree levels $r \le m$. -/
theorem exists_level_magnitudes_uniformLevelWalsh {ι : Type*} [Fintype ι] (m : ℕ) :
    ∃ a : ℕ → ℝ, (∀ r ≤ m, 0 ≤ a r) ∧
      ∀ S : Finset ι, S.card ≤ m →
        |fourierCoeff (uniformLevelWalsh (ι := ι) m) S| = a S.card := by
  let a : ℕ → ℝ := fun r ↦
    if 1 ≤ r ∧ r ≤ m then (1 / (m : ℝ)) * (1 / ((Fintype.card ι).choose r : ℝ)) else 0
  refine ⟨a, ?_, ?_⟩
  · rintro r -
    dsimp [a]
    split_ifs
    · positivity
    · exact le_rfl
  · intro S _
    rw [fourierCoeff_uniformLevelWalsh]
    dsimp [a]
    split_ifs
    · exact abs_of_nonneg (by positivity)
    · exact abs_zero

/-- For $1 \le m \le |\iota|$, `Papers.«arxiv-2609.12427».uniformLevelWalsh m` has strictly positive
variance $0 < \mathrm{Var}(f_m)$. -/
theorem cubeVar_uniformLevelWalsh_pos {ι : Type*} [Fintype ι] {m : ℕ} (hm1 : 1 ≤ m)
    (hmn : m ≤ Fintype.card ι) :
    0 < cubeVar (uniformLevelWalsh (ι := ι) m) := by
  rw [cubeVar_eq_sum_fourierWeight_Icc (hasFourierDegreeLE_uniformLevelWalsh m)]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hch_pos : (0 : ℝ) < ((Fintype.card ι).choose 1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hm1.trans hmn))
  have hfw1 : fourierWeight 1 (uniformLevelWalsh (ι := ι) m) =
      ((Fintype.card ι).choose 1 : ℝ) *
        ((1 / (m : ℝ)) * (1 / ((Fintype.card ι).choose 1 : ℝ))) ^ 2 := by
    refine fourierWeight_eq_choose_mul_sq fun S hS ↦ ?_
    rw [fourierCoeff_uniformLevelWalsh, hS, ite_eq_left ⟨le_rfl, hm1⟩,
      abs_of_nonneg (by positivity)]
  have hfw1_pos : 0 < fourierWeight 1 (uniformLevelWalsh (ι := ι) m) := by
    rw [hfw1]
    positivity
  exact lt_of_lt_of_le hfw1_pos
    (Finset.single_le_sum (fun r _ ↦ fourierWeight_nonneg r _) h1_mem)

/-- Concrete high-degree ($m = 15$, $n = 20$, with $12 \le m \le n$) joint non-vacuity benchmark
instantiating `Papers.«arxiv-2609.12427».uniformLevelWalsh` on `Fin 20 → Bool` with exact degree
$15$, supremum norm $1$, positive variance, and strictly positive Aaronson–Ambainis coordinate
influence lower bound on every coordinate $i \in \mathrm{Fin}\,20$. -/
theorem uniformLevelWalsh_high_degree_benchmark :
    let f : (Fin 20 → Bool) → ℝ := uniformLevelWalsh 15
    let fC : (Fin 20 → Bool) → ℂ := fun x ↦ (f x : ℂ)
    HasFourierDegreeLE 15 f ∧
      ¬ HasFourierDegreeLE 14 f ∧
      ‖fC‖ = 1 ∧
      0 < cubeVar f ∧
      ∀ i : Fin 20,
        0 < (aaronsonAmbainisConst / (15 : ℝ) ^ 54) * cubeVar f ^ 2 ∧
          (aaronsonAmbainisConst / (15 : ℝ) ^ 54) * cubeVar f ^ 2 ≤ coordInf i f := by
  dsimp only
  have hm1 : 1 ≤ (15 : ℕ) := by decide
  have hmn : (15 : ℕ) ≤ Fintype.card (Fin 20) := by simp
  have hdeg : HasFourierDegreeLE 15 (uniformLevelWalsh (ι := Fin 20) 15) :=
    hasFourierDegreeLE_uniformLevelWalsh 15
  have hndeg : ¬ HasFourierDegreeLE 14 (uniformLevelWalsh (ι := Fin 20) 15) :=
    not_hasFourierDegreeLE_pred_uniformLevelWalsh hm1 hmn
  have hnorm : ‖fun x : Fin 20 → Bool ↦ (uniformLevelWalsh 15 x : ℂ)‖ = 1 := by
    simpa only [boolCube_norm_eq] using norm_complex_uniformLevelWalsh_eq_one hm1 hmn
  have hvar : 0 < cubeVar (uniformLevelWalsh (ι := Fin 20) 15) :=
    cubeVar_uniformLevelWalsh_pos hm1 hmn
  refine ⟨hdeg, hndeg, hnorm, hvar, fun i ↦ ⟨?_, ?_⟩⟩
  · have hc : 0 < aaronsonAmbainisConst := aaronsonAmbainisConst_pos
    positivity
  · exact aaronsonAmbainisConst_div_mul_cubeVar_sq_le_coordInf hm1 hdeg
      (uniformLevelWalsh_mem_Icc hm1 hmn) (exists_level_magnitudes_uniformLevelWalsh 15) i

end NonVacuityWitness

end Papers.arxiv_2609_12427
end
