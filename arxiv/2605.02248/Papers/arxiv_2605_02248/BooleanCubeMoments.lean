module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.BooleanCube
public import Papers.arxiv_2605_02248.CirculantMoments

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Boolean Cube Central Moments: Dot Products, Footnote 11, and Combinatorial Grouping

Formalizes the first half of Section 4.2 and Footnote 11 (Section 4.3, line 714) of
Matthew A. Herman and Stephen Doro, *Statistics of a multi-factor function from its Fourier
transform* (`arXiv:2605.02248`), under standard Lean axioms:

1. **Self-reversed dot-product forms and variance**: `centralMoment_two_eq_dotProduct_booleanCube`
   through `centralMoment_six_eq_dotProduct_booleanCube` (via
   `centralMoment_eq_dotProduct_iterConv_booleanCube`), base cases $\mu_0 = 1$ and $\mu_1 = 0$,
   `centralMoment_two_eq_variance_of_star_eq` for real-valued functions, and the complex
   counterexample `centralMoment_two_ne_variance_complex` showing $\mu_2 \neq \sigma^2$ in general.
2. **Footnote 11 (line 714)**: `odd_moments_zero_of_odd_interactionDeg` and its `IsFourierPair`
   form (odd-degree spectrum forces the mean and all odd raw and central moments to vanish).
3. **Ordered non-DC tuples and combinatorial grouping engine**: `nonDC`, `strictNonDCTuples`,
   `annihStrictTuples`, `annihTuples`, multiplicity/parity decomposition (`tupleMult`, `tupleSupp`,
   `tupleOddSupp`, `tupleEvenSupp`), and multinomial counting lemmas.
4. **Explicit $\mathbb{Z}_2^n$ central moments (`Eq:mu2_f_Z2n`, `Eq:mu3_f_Z2n`)**:
   `centralMoment_two_booleanCube` and `centralMoment_three_booleanCube` (with `IsFourierPair`
   wrappers); higher grouped central moments $\mu_4$–$\mu_6$, Remark 6, and the `Eq:mu6_f_Z2n`
   repair live in `BooleanCubeGroupedMoments`.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 4.2 (`\label{Sec:CentralMoments_Z2n}`, lines 597–615):
  - `\label{Eq:mu2_f_Z2n}`: `centralMoment_two_eq_dotProduct_booleanCube`,
    `centralMoment_two_booleanCube`, `centralMoment_two_eq_variance_of_star_eq`,
    `centralMoment_two_ne_variance_complex`.
  - `\label{Eq:mu3_f_Z2n}`: `centralMoment_three_eq_dotProduct_booleanCube`,
    `centralMoment_three_booleanCube`.
  - `\label{Eq:mu4_f_Z2n}`–`\label{Eq:mu6_f_Z2n}` (dot-product LHS):
    `centralMoment_four_eq_dotProduct_booleanCube` through
    `centralMoment_six_eq_dotProduct_booleanCube`.
* Remark 6 base cases (lines 655–659): `centralMoment_zero_booleanCube`,
  `centralMoment_one_booleanCube`.
* Footnote 11 (line 714): `odd_moments_zero_of_odd_interactionDeg`,
  `IsFourierPair.odd_moments_zero_of_odd_interactionDeg`.

## Formalization Notes

None in these declarations (see `BooleanCubeGroupedMoments` for the Section 4.2 `Eq:mu6_f_Z2n`
line 645 multiplicity overcount repair and `BooleanCube 3` counterexample).
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators BooleanCubeOrder

/-! ### Self-Reversed Autoconvolution Dot Products and Variance on $\mathbb{Z}_2^n$ -/

section DotProductForms

/-- General $\mathbb{Z}_2^n$ autoconvolution dot-product formula for central moments: because
`negOrder g = g` on `BooleanCube n`, for any $p \le m$,
$\mu_m(\boldsymbol{f}) =
\langle\!\langle \ast^{m-p} \hat{\boldsymbol{f}}^{(\mu)},
\ast^p \hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_eq_dotProduct_iterConv_booleanCube {n : ℕ} (m p : ℕ) (hp : p ≤ m)
    (f : BooleanCube n → ℂ) :
    centralMoment m f =
      iterConv (m - p) (diminishedTransform (mean f) (forwardDFT f)) ⬝ᵥ
        iterConv p (diminishedTransform (mean f) (forwardDFT f)) := by
  rw [centralMoment_eq_generalMoment_mean,
    generalMoment_eq_dotProduct_iterConv_forwardDFT m p hp (mean f) f, negOrder_eq_self]

/-- Fourier-pair form of `centralMoment_eq_dotProduct_iterConv_booleanCube`. -/
theorem IsFourierPair.centralMoment_eq_dotProduct_iterConv_booleanCube {n : ℕ} (m p : ℕ)
    (hp : p ≤ m) {f fHat : BooleanCube n → ℂ} (hpair : IsFourierPair f fHat) :
    centralMoment m f =
      iterConv (m - p) (diminishedTransform (mean f) fHat) ⬝ᵥ
        iterConv p (diminishedTransform (mean f) fHat) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_eq_dotProduct_iterConv_booleanCube m p hp f

/-- Base case $\mu_0(\boldsymbol{f}) = 1$ on `BooleanCube n` (Remark 6). -/
theorem centralMoment_zero_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 0 f = 1 :=
  centralMoment_zero f

/-- Base case $\mu_1(\boldsymbol{f}) = 0$ on `BooleanCube n` (Remark 6). -/
theorem centralMoment_one_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 1 f = 0 :=
  centralMoment_one f

/-- Dot-product form of `Eq:mu2_f_Z2n`:
$\mu_2(\boldsymbol{f}) = \langle\!\langle \hat{\boldsymbol{f}}^{(\mu)},
\hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_two_eq_dotProduct_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 2 f =
      diminishedTransform (mean f) (forwardDFT f) ⬝ᵥ
        diminishedTransform (mean f) (forwardDFT f) := by
  simpa using centralMoment_eq_dotProduct_iterConv_booleanCube 2 1 (by decide) f

/-- Dot-product form of `Eq:mu3_f_Z2n`:
$\mu_3(\boldsymbol{f}) = \langle\!\langle \hat{\boldsymbol{f}}^{(\mu)},
\ast^2 \hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_three_eq_dotProduct_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 3 f =
      diminishedTransform (mean f) (forwardDFT f) ⬝ᵥ
        iterConv 2 (diminishedTransform (mean f) (forwardDFT f)) := by
  simpa using centralMoment_eq_dotProduct_iterConv_booleanCube 3 2 (by decide) f

/-- Dot-product form of `Eq:mu4_f_Z2n`:
$\mu_4(\boldsymbol{f}) = \langle\!\langle \ast^2 \hat{\boldsymbol{f}}^{(\mu)},
\ast^2 \hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_four_eq_dotProduct_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 4 f =
      iterConv 2 (diminishedTransform (mean f) (forwardDFT f)) ⬝ᵥ
        iterConv 2 (diminishedTransform (mean f) (forwardDFT f)) := by
  simpa using centralMoment_eq_dotProduct_iterConv_booleanCube 4 2 (by decide) f

/-- Dot-product form of `Eq:mu5_f_Z2n`:
$\mu_5(\boldsymbol{f}) = \langle\!\langle \ast^2 \hat{\boldsymbol{f}}^{(\mu)},
\ast^3 \hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_five_eq_dotProduct_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 5 f =
      iterConv 2 (diminishedTransform (mean f) (forwardDFT f)) ⬝ᵥ
        iterConv 3 (diminishedTransform (mean f) (forwardDFT f)) := by
  simpa using centralMoment_eq_dotProduct_iterConv_booleanCube 5 3 (by decide) f

/-- Dot-product form of `Eq:mu6_f_Z2n`:
$\mu_6(\boldsymbol{f}) = \langle\!\langle \ast^3 \hat{\boldsymbol{f}}^{(\mu)},
\ast^3 \hat{\boldsymbol{f}}^{(\mu)} \rangle\!\rangle$. -/
theorem centralMoment_six_eq_dotProduct_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 6 f =
      iterConv 3 (diminishedTransform (mean f) (forwardDFT f)) ⬝ᵥ
        iterConv 3 (diminishedTransform (mean f) (forwardDFT f)) := by
  simpa using centralMoment_eq_dotProduct_iterConv_booleanCube 6 3 (by decide) f

/-- For a real-valued function (`star f = f`) on `BooleanCube n`, the second central moment equals
the coerced variance: $\mu_2(\boldsymbol{f}) = \sigma^2(\boldsymbol{f})$. -/
theorem centralMoment_two_eq_variance_of_star_eq {n : ℕ} {f : BooleanCube n → ℂ}
    (hf : star f = f) :
    centralMoment 2 f = (variance f : ℂ) := by
  have hmu : star (mean f) = mean f := by
    rw [mean_def, star_mul', star_inv₀, star_natCast, star_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ congr_fun hf i
  rw [centralMoment_eq_generalMoment_mean,
    generalMoment_two_eq_sum_norm_sq_forwardDFT_of_star_eq hf hmu,
    variance_eq_groupNorm_sq_diminished_forwardDFT, groupNorm_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_pow]

/-- For general complex-valued functions on $\mathbb{Z}_2^n$, $\mu_2(\boldsymbol{f})$ need not
equal $\sigma^2(\boldsymbol{f})$ (Section 4.2, L598): on `BooleanCube 1`, taking $f_0 = i$,
$f_1 = -i$ gives $\mu_2 = -1 \neq 1 = \sigma^2$. -/
theorem centralMoment_two_ne_variance_complex :
    let f : BooleanCube 1 → ℂ := fun x ↦ if x 0 = 0 then Complex.I else -Complex.I
    centralMoment 2 f ≠ (variance f : ℂ) := by
  intro f
  have hmean : mean f = 0 := by
    rw [mean_def, Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ (fun b ↦ f (fun _ ↦ b))]
    · have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      change (Fintype.card (BooleanCube 1) : ℂ)⁻¹ * Finset.univ.sum _ = 0
      rw [hu, Finset.sum_pair (by decide)]
      simp [f]
    · intro x; congr 1
  have hcm : centralMoment 2 f = -1 := by
    rw [centralMoment_def, hmean, card_booleanCube]
    have hsum : (∑ i : BooleanCube 1, (f i - 0) ^ 2) = -2 := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _
        (fun b ↦ (f (fun _ ↦ b) - 0) ^ 2)]
      · have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        change Finset.univ.sum _ = -2
        rw [hu, Finset.sum_pair (by decide)]
        simp [f, Complex.I_sq]; norm_num
      · intro x; congr 2
    rw [hsum]; norm_num
  have hvar : variance f = 1 := by
    rw [variance_def, hmean, card_booleanCube]
    have hsum : (∑ i : BooleanCube 1, ‖f i - 0‖ ^ 2) = 2 := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _
        (fun b ↦ ‖f (fun _ ↦ b) - 0‖ ^ 2)]
      · have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        change Finset.univ.sum _ = 2
        rw [hu, Finset.sum_pair (by decide)]
        simp [f, Complex.norm_I]; norm_num
      · intro x; congr 2
    rw [hsum]; norm_num
  rw [hcm, hvar]; norm_num

end DotProductForms

/-! ### Footnote 11: Odd-Degree Spectrum Vanishing -/

section OddDegreeVanishing

/-- Footnote 11 (Section 4.3, line 714): if every nonzero Fourier coefficient $\hat{f}_j$ of
$\boldsymbol{f} : \mathbb{Z}_2^n \to \mathbb{C}$ has odd interaction degree, then the mean
$\mu(\boldsymbol{f})$ and all odd-order raw and central moments vanish. -/
theorem odd_moments_zero_of_odd_interactionDeg {n : ℕ} (f : BooleanCube n → ℂ)
    (hodd : ∀ j : BooleanCube n, forwardDFT f j ≠ 0 → Odd (interactionDeg j)) :
    mean f = 0 ∧ ∀ m : ℕ, Odd m → rawMoment m f = 0 ∧ centralMoment m f = 0 := by
  have hzero : forwardDFT f 0 = 0 := by
    by_contra hne
    have h0 := hodd 0 hne
    rw [interactionDeg_zero] at h0
    exact Nat.not_odd_zero h0
  have hmean : mean f = 0 := by rw [← forwardDFT_zero_eq_mean, hzero]
  refine ⟨hmean, fun m hm ↦ ?_⟩
  have hraw_eq : rawMoment m f = centralMoment m f := by
    rw [rawMoment_def, centralMoment_def, hmean]
    simp_rw [sub_zero]
  have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Nat.not_odd_zero hm)
  have hraw : rawMoment m f = 0 := by
    rw [rawMoment_eq_sum_annihilating_forwardDFT hm_ge f]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hprod
    have hq : ∀ q : Fin m, forwardDFT f (j q) ≠ 0 := fun q hq0 ↦
      hprod (Finset.prod_eq_zero (Finset.mem_univ q) hq0)
    have heven := fin_even_sum_interactionDeg_of_sum_eq_zero j hj
    have hsum_z2 : (∑ q : Fin m, (interactionDeg (j q) : ZMod 2)) = (m : ZMod 2) := by
      calc ∑ q : Fin m, (interactionDeg (j q) : ZMod 2)
          = ∑ _q : Fin m, (1 : ZMod 2) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [← Nat.mod_add_div (interactionDeg (j q)) 2,
                Nat.odd_iff.mp (hodd (j q) (hq q))]
              push_cast
              have h2 : (2 : ZMod 2) = 0 := by decide
              simp [h2]
        _ = (m : ZMod 2) := by simp
    have hz0 : (m : ZMod 2) = 0 := by
      rw [← hsum_z2, ← Nat.cast_sum,
        (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp heven)]
    have hm1 : (m : ZMod 2) = 1 := by
      rw [← Nat.mod_add_div m 2, Nat.odd_iff.mp hm]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hz0] at hm1
    exact absurd hm1 (by decide)
  exact ⟨hraw, hraw_eq ▸ hraw⟩

/-- Fourier-pair form of Footnote 11 (`odd_moments_zero_of_odd_interactionDeg`). -/
theorem IsFourierPair.odd_moments_zero_of_odd_interactionDeg {n : ℕ}
    {f fHat : BooleanCube n → ℂ} (hpair : IsFourierPair f fHat)
    (hodd : ∀ j : BooleanCube n, fHat j ≠ 0 → Odd (interactionDeg j)) :
    mean f = 0 ∧ ∀ m : ℕ, Odd m → rawMoment m f = 0 ∧ centralMoment m f = 0 := by
  rw [(isFourierPair_iff f fHat).mp hpair] at hodd
  exact Papers.arxiv_2605_02248.odd_moments_zero_of_odd_interactionDeg f hodd

end OddDegreeVanishing

/-! ### Ordered-Tuple Index Sets and Combinatorial Grouping Engine -/

section OrderedTupleSets

/-- The non-DC subset $\mathbb{Z}_2^n \setminus \{0\}$ of `BooleanCube n`. -/
def nonDC (n : ℕ) : Finset (BooleanCube n) :=
  Finset.univ.erase 0

theorem nonDC_def (n : ℕ) : nonDC n = Finset.univ.erase 0 := by rfl

@[simp, grind =]
theorem mem_nonDC {n : ℕ} (j : BooleanCube n) : j ∈ nonDC n ↔ j ≠ 0 := by
  simp [nonDC_def]

/-- Strictly increasing $k$-tuples of nonzero elements of $\mathbb{Z}_2^n$ under
`BooleanCubeOrder`. -/
def strictNonDCTuples (n k : ℕ) : Finset (Fin k → BooleanCube n) :=
  Finset.univ.filter fun t ↦ (∀ i, t i ≠ 0) ∧ ∀ a b : Fin k, a < b → t a < t b

theorem strictNonDCTuples_def (n k : ℕ) :
    strictNonDCTuples n k =
      Finset.univ.filter fun t : Fin k → BooleanCube n ↦
        (∀ i, t i ≠ 0) ∧ ∀ a b : Fin k, a < b → t a < t b := by
  rfl

@[simp, grind =]
theorem mem_strictNonDCTuples {n k : ℕ} (t : Fin k → BooleanCube n) :
    t ∈ strictNonDCTuples n k ↔ (∀ i, t i ≠ 0) ∧ StrictMono t := by
  rw [strictNonDCTuples_def, Finset.mem_filter]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, fun a b hab ↦ h2 a b hab⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_univ _, h1, fun a b hab ↦ h2 hab⟩⟩

/-- Strictly increasing annihilating $k$-tuples of nonzero elements of $\mathbb{Z}_2^n$:
$0 < t_0 < \cdots < t_{k-1}$ with $\sum_{i=0}^{k-1} t_i = 0$. -/
def annihStrictTuples (n k : ℕ) : Finset (Fin k → BooleanCube n) :=
  (strictNonDCTuples n k).filter fun t ↦ ∑ i, t i = 0

theorem annihStrictTuples_def (n k : ℕ) :
    annihStrictTuples n k = (strictNonDCTuples n k).filter fun t ↦ ∑ i, t i = 0 := by rfl

@[simp, grind =]
theorem mem_annihStrictTuples {n k : ℕ} (t : Fin k → BooleanCube n) :
    t ∈ annihStrictTuples n k ↔ (∀ i, t i ≠ 0) ∧ StrictMono t ∧ ∑ i, t i = 0 := by
  rw [annihStrictTuples_def, Finset.mem_filter, mem_strictNonDCTuples]
  tauto

/-- The set of non-DC annihilating $m$-tuples in `BooleanCube n`:
$j : \mathrm{Fin}\, m \to \mathbb{Z}_2^n \setminus \{0\}$ with $\sum_q j_q = 0$. -/
def annihTuples (n m : ℕ) : Finset (Fin m → BooleanCube n) :=
  Finset.univ.filter fun j ↦ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0

theorem annihTuples_def (n m : ℕ) :
    annihTuples n m =
      Finset.univ.filter fun j : Fin m → BooleanCube n ↦
        (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0 := by rfl

@[simp, grind =]
theorem mem_annihTuples {n m : ℕ} (j : Fin m → BooleanCube n) :
    j ∈ annihTuples n m ↔ (∀ q, j q ≠ 0) ∧ ∑ q, j q = 0 := by
  rw [annihTuples_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem centralMoment_eq_sum_annihTuples {n m : ℕ} (hm : 1 ≤ m) (f : BooleanCube n → ℂ) :
    centralMoment m f = ∑ j ∈ annihTuples n m, ∏ q : Fin m, forwardDFT f (j q) := by
  rw [centralMoment_eq_sum_annihilating_forwardDFT hm f]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp

theorem mem_strictNonDCTuples_two {n : ℕ} (t : Fin 2 → BooleanCube n) :
    t ∈ strictNonDCTuples n 2 ↔ t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ t 0 < t 1 := by
  rw [mem_strictNonDCTuples, Fin.forall_fin_two]
  refine ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0.1, h0.2, hlt (by decide : (0 : Fin 2) < 1)⟩,
    fun ⟨h0, h1, hlt⟩ ↦ ⟨⟨h0, h1⟩, fun a b hab ↦ ?_⟩⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hlt

theorem mem_strictNonDCTuples_three {n : ℕ} (t : Fin 3 → BooleanCube n) :
    t ∈ strictNonDCTuples n 3 ↔
      t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ t 2 ≠ 0 ∧ t 0 < t 1 ∧ t 1 < t 2 := by
  rw [mem_strictNonDCTuples]
  refine ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0 0, h0 1, h0 2, hlt (by decide : (0 : Fin 3) < 1),
      hlt (by decide : (1 : Fin 3) < 2)⟩,
    fun ⟨h0, h1, h2, h01, h12⟩ ↦ ⟨fun i ↦ by fin_cases i <;> assumption, fun a b hab ↦ ?_⟩⟩
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact h01 | exact h12 | exact h01.trans h12

theorem mem_annihStrictTuples_three {n : ℕ} (t : Fin 3 → BooleanCube n) :
    t ∈ annihStrictTuples n 3 ↔
      t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ t 2 ≠ 0 ∧ t 0 < t 1 ∧ t 1 < t 2 ∧ t 0 + t 1 + t 2 = 0 := by
  rw [annihStrictTuples_def, Finset.mem_filter, mem_strictNonDCTuples_three, Fin.sum_univ_three]
  tauto

theorem mem_annihStrictTuples_four {n : ℕ} (t : Fin 4 → BooleanCube n) :
    t ∈ annihStrictTuples n 4 ↔
      t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ t 2 ≠ 0 ∧ t 3 ≠ 0 ∧
        t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 ∧ t 0 + t 1 + t 2 + t 3 = 0 := by
  rw [annihStrictTuples_def, Finset.mem_filter, mem_strictNonDCTuples, Fin.sum_univ_four]
  constructor
  · rintro ⟨⟨hne, hlt⟩, hsum⟩
    exact ⟨hne 0, hne 1, hne 2, hne 3,
      hlt (by decide : (0 : Fin 4) < 1), hlt (by decide : (1 : Fin 4) < 2),
      hlt (by decide : (2 : Fin 4) < 3), hsum⟩
  · rintro ⟨h0, h1, h2, h3, h01, h12, h23, hsum⟩
    refine ⟨⟨fun i ↦ by fin_cases i <;> assumption, fun a b hab ↦ ?_⟩, hsum⟩
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | exact h01 | exact h12 | exact h23
      | exact h01.trans h12 | exact h12.trans h23 | exact (h01.trans h12).trans h23

theorem sum_image_strictNonDCTuples_two {n : ℕ} {t : Fin 2 → BooleanCube n}
    (ht : t ∈ strictNonDCTuples n 2) (g : BooleanCube n → ℂ) :
    ∑ p ∈ Finset.univ.image t, g p = g (t 0) + g (t 1) := by
  rw [mem_strictNonDCTuples] at ht
  rw [Finset.sum_image (fun a _ b _ h ↦ ht.2.injective h), Fin.sum_univ_two]

theorem sum_image_annihStrictTuples_three {n : ℕ} {t : Fin 3 → BooleanCube n}
    (ht : t ∈ annihStrictTuples n 3) (g : BooleanCube n → ℂ) :
    ∑ q ∈ Finset.univ.image t, g q = g (t 0) + g (t 1) + g (t 2) := by
  rw [mem_annihStrictTuples] at ht
  rw [Finset.sum_image (fun a _ b _ h ↦ ht.2.1.injective h), Fin.sum_univ_three]

theorem sum_image_annihStrictTuples_four {n : ℕ} {t : Fin 4 → BooleanCube n}
    (ht : t ∈ annihStrictTuples n 4) (g : BooleanCube n → ℂ) :
    ∑ r ∈ Finset.univ.image t, g r = g (t 0) + g (t 1) + g (t 2) + g (t 3) := by
  rw [mem_annihStrictTuples] at ht
  rw [Finset.sum_image (fun a _ b _ h ↦ ht.2.1.injective h), Fin.sum_univ_four]

private lemma image_orderEmbOfFin_eq {α : Type*} [DecidableEq α] [LinearOrder α]
    (S : Finset α) {k : ℕ} (hS : S.card = k) :
    Finset.univ.image (S.orderEmbOfFin hS) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hS]
  rfl

/-- Sum over $k$-element subsets of $\mathbb{Z}_2^n \setminus \{0\}$ satisfying `Q` equals the
sum over `strictNonDCTuples n k` satisfying `Q (Finset.univ.image t)`. -/
theorem sum_nonDCSubsets_eq_sum_strict {n k : ℕ}
    (Q : Finset (BooleanCube n) → Prop) [DecidablePred Q]
    (G : Finset (BooleanCube n) → ℂ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (BooleanCube n) ↦ 0 ∉ S ∧ S.card = k ∧ Q S), G S) =
      ∑ t ∈ (strictNonDCTuples n k).filter (fun t ↦ Q (Finset.univ.image t)),
        G (Finset.univ.image t) := by
  refine Finset.sum_bij'
    (fun S hS ↦ ⇑(S.orderEmbOfFin (Finset.mem_filter.mp hS).2.2.1))
    (fun t _ ↦ Finset.univ.image t)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_filter.mp hS
    have h0 : 0 ∉ S := hS'.2.1
    have hcard : S.card = k := hS'.2.2.1
    have hQ : Q S := hS'.2.2.2
    rw [Finset.mem_filter, mem_strictNonDCTuples]
    refine ⟨⟨fun i hi ↦ h0 (hi ▸ S.orderEmbOfFin_mem hcard i),
      (S.orderEmbOfFin hcard).strictMono⟩, ?_⟩
    simpa [image_orderEmbOfFin_eq S hcard] using hQ
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have ht0 := (mem_strictNonDCTuples t).mp ht'.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ht'.2⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ ht0.1 i hi
    · rw [Finset.card_image_of_injective _ ht0.2.injective, Finset.card_fin]
  · intro S hS
    exact image_orderEmbOfFin_eq S (Finset.mem_filter.mp hS).2.2.1
  · intro t ht
    have ht0 := (mem_strictNonDCTuples t).mp (Finset.mem_filter.mp ht).1
    have hcard : (Finset.univ.image t).card = k := by
      rw [Finset.card_image_of_injective _ ht0.2.injective, Finset.card_fin]
    exact (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ht0.2).symm
  · intro S hS
    rw [image_orderEmbOfFin_eq S (Finset.mem_filter.mp hS).2.2.1]

/-- For any subset $A \subseteq \mathbb{Z}_2^n \setminus \{0\}$, the number of strictly ordered
$k$-tuples inside $A$ equals $\binom{|A|}{k}$. -/
theorem card_strictNonDCTuples_subset {n k : ℕ} (A : Finset (BooleanCube n)) (hA : 0 ∉ A) :
    ((strictNonDCTuples n k).filter (fun t ↦ ∀ i, t i ∈ A)).card = Nat.choose A.card k := by
  rw [← Finset.card_powersetCard k A]
  refine Finset.card_bij'
    (fun t _ ↦ Finset.univ.image t)
    (fun S hS ↦ ⇑(S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2))
    ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have ht0 := (mem_strictNonDCTuples t).mp ht'.1
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact ht'.2 i
    · rw [Finset.card_image_of_injective _ ht0.2.injective, Finset.card_fin]
  · intro S hS
    have hS' := Finset.mem_powersetCard.mp hS
    rw [Finset.mem_filter, mem_strictNonDCTuples]
    refine ⟨⟨fun i hi ↦ hA (hS'.1 (hi ▸ S.orderEmbOfFin_mem hS'.2 i)),
      (S.orderEmbOfFin hS'.2).strictMono⟩, fun i ↦ hS'.1 (S.orderEmbOfFin_mem hS'.2 i)⟩
  · intro t ht
    have ht0 := (mem_strictNonDCTuples t).mp (Finset.mem_filter.mp ht).1
    have hcard : (Finset.univ.image t).card = k := by
      rw [Finset.card_image_of_injective _ ht0.2.injective, Finset.card_fin]
    exact (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ht0.2).symm
  · intro S hS
    exact image_orderEmbOfFin_eq S (Finset.mem_powersetCard.mp hS).2

end OrderedTupleSets

section CombinatorialEngine

/-- Multiplicity of `x` in the tuple `j : Fin m → α`. -/
def tupleMult {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) (x : α) : ℕ :=
  (Finset.univ.filter fun q : Fin m ↦ j q = x).card

theorem tupleMult_def {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) (x : α) :
    tupleMult j x = (Finset.univ.filter fun q : Fin m ↦ j q = x).card := by rfl

/-- Support (image) of the tuple `j : Fin m → α`. -/
def tupleSupp {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) : Finset α :=
  Finset.univ.image j

theorem tupleSupp_def {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) :
    tupleSupp j = Finset.univ.image j := by rfl

/-- Elements appearing an odd number of times in `j : Fin m → α`. -/
def tupleOddSupp {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) : Finset α :=
  (tupleSupp j).filter fun x ↦ tupleMult j x % 2 = 1

theorem tupleOddSupp_def {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) :
    tupleOddSupp j = (tupleSupp j).filter fun x ↦ tupleMult j x % 2 = 1 := by rfl

/-- Elements appearing an even positive number of times in `j : Fin m → α`. -/
def tupleEvenSupp {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) : Finset α :=
  (tupleSupp j).filter fun x ↦ tupleMult j x % 2 = 0

theorem tupleEvenSupp_def {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) :
    tupleEvenSupp j = (tupleSupp j).filter fun x ↦ tupleMult j x % 2 = 0 := by rfl

theorem mem_tupleSupp_iff_pos_mult {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α)
    (x : α) : x ∈ tupleSupp j ↔ 0 < tupleMult j x := by
  rw [tupleSupp_def, tupleMult_def, Finset.card_pos, Finset.mem_image]
  constructor
  · rintro ⟨q, _, rfl⟩; exact ⟨q, by simp⟩
  · rintro ⟨q, hq⟩; exact ⟨q, Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩

theorem tupleSupp_eq_odd_union_even {α : Type*} [DecidableEq α] {m : ℕ}
    (j : Fin m → α) : tupleSupp j = tupleOddSupp j ∪ tupleEvenSupp j := by
  ext x
  simp only [tupleOddSupp_def, tupleEvenSupp_def, Finset.mem_union, Finset.mem_filter]
  by_cases hx : x ∈ tupleSupp j <;> simp [hx]
  omega

theorem disjoint_tupleOddSupp_evenSupp {α : Type*} [DecidableEq α] {m : ℕ}
    (j : Fin m → α) : Disjoint (tupleOddSupp j) (tupleEvenSupp j) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [tupleOddSupp_def, tupleEvenSupp_def, Finset.mem_filter] at hx1 hx2
  omega

theorem sum_tupleMult_eq {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) :
    ∑ x ∈ tupleSupp j, tupleMult j x = m := by
  have h := Finset.card_eq_sum_card_fiberwise (f := j) (s := (Finset.univ : Finset (Fin m)))
    (t := tupleSupp j) (fun q _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ q))
  simpa [tupleMult_def] using h.symm

theorem prod_eq_prod_pow_tupleMult {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α)
    (g : α → ℂ) : ∏ q : Fin m, g (j q) = ∏ x ∈ tupleSupp j, g x ^ tupleMult j x := by
  calc ∏ q : Fin m, g (j q)
      = ∏ x ∈ tupleSupp j, ∏ q ∈ Finset.univ.filter (fun q : Fin m ↦ j q = x), g (j q) :=
          (Finset.prod_fiberwise_of_maps_to
            (fun q _ ↦ Finset.mem_image_of_mem j (Finset.mem_univ q))
            (fun q ↦ g (j q))).symm
    _ = ∏ x ∈ tupleSupp j, g x ^ tupleMult j x := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          have hcongr : ∏ q ∈ Finset.univ.filter (fun q ↦ j q = x), g (j q) =
              ∏ _q ∈ Finset.univ.filter (fun q ↦ j q = x), g x :=
            Finset.prod_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
          rw [hcongr, Finset.prod_const, tupleMult_def]

private lemma nsmul_booleanCube_eq {n : ℕ} (k : ℕ) (x : BooleanCube n) :
    k • x = if k % 2 = 0 then 0 else x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp [two_nsmul_eq_zero]
    · omega

theorem sum_booleanCube_eq_sum_tupleOddSupp {n m : ℕ} (j : Fin m → BooleanCube n) :
    ∑ q : Fin m, j q = ∑ x ∈ tupleOddSupp j, x := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := tupleSupp j)
    (fun q _ ↦ Finset.mem_image_of_mem j (Finset.mem_univ q)) j]
  have hterm : ∀ x : BooleanCube n,
      (∑ q ∈ Finset.univ.filter (fun q ↦ j q = x), j q) =
        if tupleMult j x % 2 = 1 then x else 0 := by
    intro x
    have hcongr : (∑ q ∈ Finset.univ.filter (fun q ↦ j q = x), j q) =
        ∑ _q ∈ Finset.univ.filter (fun q ↦ j q = x), x :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, ← tupleMult_def, nsmul_booleanCube_eq]
    split_ifs <;> first | rfl | omega
  simp_rw [hterm]
  rw [← Finset.sum_filter, tupleOddSupp_def]

private lemma finset_sum_nat_mod {α : Type*} (s : Finset α) (f : α → ℕ)
    (d : ℕ) : (∑ x ∈ s, f x) % d = (∑ x ∈ s, f x % d) % d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]

theorem tupleOddSupp_card_mod_two {α : Type*} [DecidableEq α] {m : ℕ} (j : Fin m → α) :
    (tupleOddSupp j).card % 2 = m % 2 := by
  have hm : m = ∑ x ∈ tupleOddSupp j, tupleMult j x + ∑ x ∈ tupleEvenSupp j, tupleMult j x := by
    rw [← Finset.sum_union (disjoint_tupleOddSupp_evenSupp j), ← tupleSupp_eq_odd_union_even,
      sum_tupleMult_eq]
  have ha : (∑ x ∈ tupleOddSupp j, tupleMult j x) % 2 = (tupleOddSupp j).card % 2 := by
    rw [finset_sum_nat_mod]
    congr 1
    calc ∑ x ∈ tupleOddSupp j, tupleMult j x % 2
        = ∑ _x ∈ tupleOddSupp j, 1 := Finset.sum_congr rfl fun x hx ↦
            (Finset.mem_filter.mp hx).2
      _ = (tupleOddSupp j).card := by simp
  have hb : (∑ x ∈ tupleEvenSupp j, tupleMult j x) % 2 = 0 := by
    rw [finset_sum_nat_mod]
    have h0 : ∑ x ∈ tupleEvenSupp j, tupleMult j x % 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
    rw [h0]
  conv_rhs => rw [hm, Nat.add_mod, ha, hb, add_zero, Nat.mod_mod]

theorem card_tupleOddSupp_add_two_mul_evenSupp_le {α : Type*} [DecidableEq α] {m : ℕ}
    (j : Fin m → α) : (tupleOddSupp j).card + 2 * (tupleEvenSupp j).card ≤ m := by
  have hm : m = ∑ x ∈ tupleOddSupp j, tupleMult j x + ∑ x ∈ tupleEvenSupp j, tupleMult j x := by
    rw [← Finset.sum_union (disjoint_tupleOddSupp_evenSupp j), ← tupleSupp_eq_odd_union_even,
      sum_tupleMult_eq]
  have h1 : (tupleOddSupp j).card ≤ ∑ x ∈ tupleOddSupp j, tupleMult j x := by
    calc (tupleOddSupp j).card
        = ∑ _x ∈ tupleOddSupp j, 1 := by simp
      _ ≤ ∑ x ∈ tupleOddSupp j, tupleMult j x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hp := (mem_tupleSupp_iff_pos_mult j x).mp (Finset.mem_filter.mp hx).1
          omega
  have h2 : 2 * (tupleEvenSupp j).card ≤ ∑ x ∈ tupleEvenSupp j, tupleMult j x := by
    calc 2 * (tupleEvenSupp j).card
        = ∑ _x ∈ tupleEvenSupp j, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ tupleEvenSupp j, tupleMult j x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hxf := Finset.mem_filter.mp hx
          have hp := (mem_tupleSupp_iff_pos_mult j x).mp hxf.1
          omega
  omega

theorem tupleOddSupp_card_ne_one_two {n m : ℕ} {j : Fin m → BooleanCube n}
    (hne : ∀ q, j q ≠ 0) (hsum : ∑ q, j q = 0) :
    (tupleOddSupp j).card ≠ 1 ∧ (tupleOddSupp j).card ≠ 2 := by
  have hodd_sum : ∑ x ∈ tupleOddSupp j, x = 0 := by
    rw [← sum_booleanCube_eq_sum_tupleOddSupp, hsum]
  have h0 : ∀ x ∈ tupleOddSupp j, x ≠ 0 := by
    intro x hx
    have hxs : x ∈ tupleSupp j := (Finset.mem_filter.mp hx).1
    rcases Finset.mem_image.mp hxs with ⟨q, _, rfl⟩
    exact hne q
  refine ⟨?_, ?_⟩
  · intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
    rw [hx, Finset.sum_singleton] at hodd_sum
    exact h0 x (hx ▸ Finset.mem_singleton_self x) hodd_sum
  · intro h2
    rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hset⟩
    rw [hset, Finset.sum_pair hxy] at hodd_sum
    have heq : x = y := by
      have hn : x = -y := eq_neg_of_add_eq_zero_left hodd_sum
      rwa [neg_eq_self] at hn
    exact hxy heq

theorem eq_of_le_sum_eq_mul_card {α : Type*} {S : Finset α}
    {f : α → ℕ} {c : ℕ} (hle : ∀ x ∈ S, c ≤ f x) (hsum : ∑ x ∈ S, f x = c * S.card) :
    ∀ x ∈ S, f x = c := by
  classical
  intro x hx
  by_contra hne
  have hge : c + 1 ≤ f x := by have := hle x hx; omega
  have hsub : c * (S.card - 1) ≤ ∑ y ∈ S.erase x, f y := by
    calc c * (S.card - 1)
        = ∑ _y ∈ S.erase x, c := by simp [Finset.card_erase_of_mem hx, mul_comm]
      _ ≤ ∑ y ∈ S.erase x, f y :=
          Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
  have hs2 : ∑ y ∈ S, f y = f x + ∑ y ∈ S.erase x, f y := (Finset.add_sum_erase S f hx).symm
  have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hmul : c * (S.card - 1) + c = c * S.card := by
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right c hpos_card)]
  omega

theorem exists_unique_three_of_odd_sum {α : Type*} [DecidableEq α] {S : Finset α}
    {f : α → ℕ} (hodd : ∀ x ∈ S, 1 ≤ f x ∧ f x % 2 = 1) (hsum : ∑ x ∈ S, f x = S.card + 2) :
    ∃ r ∈ S, f r = 3 ∧ ∀ x ∈ S.erase r, f x = 1 := by
  have hex : ∃ r ∈ S, f r ≠ 1 := by
    by_contra hall
    push Not at hall
    have heq : ∑ x ∈ S, f x = S.card := by
      calc ∑ x ∈ S, f x = ∑ _x ∈ S, 1 := Finset.sum_congr rfl hall
        _ = S.card := by simp
    omega
  rcases hex with ⟨r, hrS, hr1⟩
  have hr_ge : 3 ≤ f r := by have := hodd r hrS; omega
  have hsub : S.card - 1 ≤ ∑ y ∈ S.erase r, f y := by
    calc S.card - 1 = ∑ _y ∈ S.erase r, 1 := by simp [Finset.card_erase_of_mem hrS]
      _ ≤ ∑ y ∈ S.erase r, f y :=
          Finset.sum_le_sum fun y hy ↦ (hodd y (Finset.mem_of_mem_erase hy)).1
  have hs2 : ∑ y ∈ S, f y = f r + ∑ y ∈ S.erase r, f y := (Finset.add_sum_erase S f hrS).symm
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hrS⟩
  have hr3 : f r = 3 := by omega
  have hsum' : ∑ y ∈ S.erase r, f y = 1 * (S.erase r).card := by
    rw [Finset.card_erase_of_mem hrS]; omega
  exact ⟨r, hrS, hr3, eq_of_le_sum_eq_mul_card
    (fun y hy ↦ (hodd y (Finset.mem_of_mem_erase hy)).1) hsum'⟩

theorem card_filter_single_mult_and_distinct {α : Type*} [Fintype α] [DecidableEq α]
    {m k : ℕ} (_hk : k ≤ m) (r : α) (S : Finset α) (hr : r ∉ S) (hS : S.card = m - k) :
    (Finset.univ.filter fun j : Fin m → α ↦
      (∀ q, j q ∈ insert r S) ∧ tupleMult j r = k ∧ ∀ x ∈ S, tupleMult j x = 1).card =
      Nat.choose m k * (m - k).factorial := by
  classical
  let U : Finset (Fin m) := Finset.univ
  let F : Finset (Fin m → α) := Finset.univ.filter fun j : Fin m → α ↦
    (∀ q, j q ∈ insert r S) ∧ tupleMult j r = k ∧ ∀ x ∈ S, tupleMult j x = 1
  let fiberMap : (Fin m → α) → Finset (Fin m) := fun j ↦ U.filter fun q ↦ j q = r
  have hmaps : ∀ j ∈ F, fiberMap j ∈ U.powersetCard k := fun j hj ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hj).2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ A ∈ U.powersetCard k,
      (F.filter fun j ↦ fiberMap j = A).card = (m - k).factorial := fun A hA ↦ by
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hcard_eq : Fintype.card ↥(U \ A) = Fintype.card ↥S := by
      simp [U, hAc, hS]
    let e0 : ↥(U \ A) ≃ ↥S := Fintype.equivOfCardEq hcard_eq
    have hperm : Fintype.card (↥(U \ A) ≃ ↥S) = (m - k).factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl ↥S)), Fintype.card_perm,
        Fintype.card_coe, hS]
    rw [← hperm, ← Finset.card_univ]
    refine Finset.card_bij'
      (fun j hj ↦
        let hjf := Finset.mem_filter.mp hj
        let hjF := (Finset.mem_filter.mp hjf.1).2
        have hne : ∀ q : ↥(U \ A), j q.1 ≠ r := fun q he ↦ by
          have hmem : q.1 ∈ fiberMap j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          rw [hjf.2] at hmem
          exact (Finset.mem_sdiff.mp q.2).2 hmem
        let g : ↥(U \ A) → ↥S := fun q ↦
          ⟨j q.1, (Finset.mem_insert.mp (hjF.1 q.1)).resolve_left (hne q)⟩
        have hinj : Function.Injective g := fun q₁ q₂ heq ↦ by
          have hval : j q₁.1 = j q₂.1 := congr_arg Subtype.val heq
          have hmemS : j q₁.1 ∈ S := (Finset.mem_insert.mp (hjF.1 q₁.1)).resolve_left (hne q₁)
          have hm1 : (Finset.univ.filter fun q ↦ j q = j q₁.1).card ≤ 1 :=
            le_of_eq (hjF.2.2 _ hmemS)
          exact Subtype.ext (Finset.card_le_one.mp hm1 q₁.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) q₂.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm⟩))
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard_eq⟩))
      (fun e _ q ↦ if hq : q ∈ A then r else
        (e ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩⟩ : α))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e _
      let j : Fin m → α := fun q ↦ if hq : q ∈ A then r else
        (e ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩⟩ : α)
      have hrange : ∀ q, j q ∈ insert r S := fun q ↦ by
        dsimp [j]; split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (e _).2
      have hfib_eq : fiberMap j = A := by
        ext q; simp only [fiberMap, U, Finset.mem_filter, Finset.mem_univ, true_and, j]
        split_ifs with hq
        · exact ⟨fun _ ↦ hq, fun _ ↦ rfl⟩
        · exact ⟨fun he ↦ absurd (he ▸ (e _).2) hr, fun hm ↦ absurd hm hq⟩
      have hmx : ∀ x ∈ S, tupleMult j x = 1 := fun x hx ↦ by
        let q0 : ↥(U \ A) := e.symm ⟨x, hx⟩
        have hfilt : (Finset.univ.filter fun q : Fin m ↦ j q = x) = {q0.1} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, j]
          split_ifs with hq
          · refine ⟨fun he ↦ absurd (he ▸ hx) hr, fun he ↦ ?_⟩
            have hqs := q0.2; rw [← he] at hqs
            exact absurd hq (Finset.mem_sdiff.mp hqs).2
          · constructor
            · intro he
              have hsub : e ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩⟩ = ⟨x, hx⟩ :=
                Subtype.ext he
              have heq := congr_arg e.symm hsub
              rw [e.symm_apply_apply] at heq
              exact congr_arg Subtype.val heq
            · rintro rfl
              have hsub : (⟨q0.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q0.1, hq⟩⟩ : ↥(U \ A)) =
                  q0 := Subtype.ext rfl
              rw [hsub]; dsimp [q0]; rw [e.apply_symm_apply]
        rw [tupleMult_def, hfilt, Finset.card_singleton]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange,
          by rw [tupleMult_def]; exact (congrArg Finset.card hfib_eq).trans hAc, hmx⟩, hfib_eq⟩
    · intro j hj
      have hjf := Finset.mem_filter.mp hj
      funext q; dsimp only
      split_ifs with hq
      · rw [← hjf.2] at hq; exact (Finset.mem_filter.mp hq).2.symm
      · rfl
    · intro e _
      refine Equiv.ext fun ⟨q, hq⟩ ↦ Subtype.ext ?_
      simp [(Finset.mem_sdiff.mp hq).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem card_filter_two_vals {α : Type*} [Fintype α] [DecidableEq α]
    {m k : ℕ} (_hk : k ≤ m) {a b : α} (hab : a ≠ b) :
    (Finset.univ.filter fun j : Fin m → α ↦
      (∀ q, j q = a ∨ j q = b) ∧ tupleMult j a = k).card = Nat.choose m k := by
  have hcard_target : ((Finset.univ : Finset (Fin m)).powersetCard k).card = Nat.choose m k := by
    simp
  rw [← hcard_target]
  refine Finset.card_bij'
    (fun j _ ↦ Finset.univ.filter fun q ↦ j q = a)
    (fun A _ q ↦ if q ∈ A then a else b)
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hj).2.2⟩
  · intro A hA
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hfilt : (Finset.univ.filter fun q : Fin m ↦ (if q ∈ A then a else b) = a) = A := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hq
      · exact ⟨fun _ ↦ hq, fun _ ↦ rfl⟩
      · exact ⟨fun he ↦ absurd he hab.symm, fun hmem ↦ absurd hmem hq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ ?_,
      by rw [tupleMult_def, hfilt, hAc]⟩
    dsimp only; split_ifs <;> simp
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2.1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hq
    · exact hq.symm
    · exact ((hj' q).resolve_left hq).symm
  · intro A _
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hq
    · exact ⟨fun _ ↦ hq, fun _ ↦ rfl⟩
    · exact ⟨fun he ↦ absurd he hab.symm, fun hmem ↦ absurd hmem hq⟩

theorem sum_annih_zero_one {n m : ℕ} (hm : 1 ≤ m) (hm_even : m % 2 = 0)
    (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n m).filter
        (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 1),
      ∏ q : Fin m, g (j q)) = ∑ a ∈ nonDC n, g a ^ m := by
  let q₀ : Fin m := ⟨0, hm⟩
  refine Finset.sum_bij'
    (fun j _ ↦ j q₀)
    (fun a _ _ ↦ a)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    rw [mem_nonDC]
    exact ((mem_annihTuples j).mp hj'.1).1 q₀
  · intro a ha
    rw [mem_nonDC] at ha
    let j : Fin m → BooleanCube n := fun _ ↦ a
    have hsupp : tupleSupp j = {a} := by
      ext x
      simp only [tupleSupp_def, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, j]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨q₀, h.symm⟩⟩
    have hmult : tupleMult j a = m := by simp [tupleMult_def, j]
    have hodd : tupleOddSupp j = ∅ := by
      simp [tupleOddSupp_def, hsupp, hmult, hm_even]
    have heven : tupleEvenSupp j = {a} := by
      simp [tupleEvenSupp_def, hsupp, hmult, hm_even]
    have hsum : ∑ q : Fin m, j q = 0 := by
      rw [sum_booleanCube_eq_sum_tupleOddSupp, hodd, Finset.sum_empty]
    refine Finset.mem_filter.mpr ⟨(mem_annihTuples j).mpr ⟨fun _ ↦ ha, hsum⟩, ?_, ?_⟩
    · change (tupleOddSupp j).card = 0; rw [hodd, Finset.card_empty]
    · change (tupleEvenSupp j).card = 1; rw [heven, Finset.card_singleton]
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hsupp_card : (tupleSupp j).card = 1 := by
      rw [tupleSupp_eq_odd_union_even,
        Finset.card_union_of_disjoint (disjoint_tupleOddSupp_evenSupp j), hj'.1, hj'.2]
    rcases Finset.card_eq_one.mp hsupp_card with ⟨a, ha⟩
    have hq₀ : j q₀ = a := by
      have hm1 : j q₀ ∈ tupleSupp j := Finset.mem_image_of_mem _ (Finset.mem_univ q₀)
      rw [ha, Finset.mem_singleton] at hm1; exact hm1
    funext q
    have hm2 : j q ∈ tupleSupp j := Finset.mem_image_of_mem _ (Finset.mem_univ q)
    rw [ha, Finset.mem_singleton] at hm2
    exact hq₀.trans hm2.symm
  · intro _ _; rfl
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hsupp_card : (tupleSupp j).card = 1 := by
      rw [tupleSupp_eq_odd_union_even,
        Finset.card_union_of_disjoint (disjoint_tupleOddSupp_evenSupp j), hj'.1, hj'.2]
    rcases Finset.card_eq_one.mp hsupp_card with ⟨a, ha⟩
    have hconst : ∀ q : Fin m, j q = j q₀ := fun q ↦ by
      have hm1 : j q ∈ tupleSupp j := Finset.mem_image_of_mem _ (Finset.mem_univ q)
      have hm2 : j q₀ ∈ tupleSupp j := Finset.mem_image_of_mem _ (Finset.mem_univ q₀)
      rw [ha, Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
    calc ∏ q : Fin m, g (j q) = ∏ _q : Fin m, g (j q₀) :=
          Finset.prod_congr rfl fun q _ ↦ by rw [hconst q]
      _ = g (j q₀) ^ m := by simp

theorem sum_annih_all_odd {n m : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n m).filter
        (fun j ↦ (tupleOddSupp j).card = m ∧ (tupleEvenSupp j).card = 0),
      ∏ q : Fin m, g (j q)) =
      (m.factorial : ℂ) * ∑ t ∈ annihStrictTuples n m, ∏ i : Fin m, g (t i) := by
  let F := (annihTuples n m).filter
    (fun j ↦ (tupleOddSupp j).card = m ∧ (tupleEvenSupp j).card = 0)
  let T : Finset (Finset (BooleanCube n)) :=
    Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = m ∧ ∑ x ∈ S, x = 0
  have hmaps : ∀ j ∈ F, tupleOddSupp j ∈ T := fun j hj ↦ by
    have hj' := Finset.mem_filter.mp hj
    have hja := (mem_annihTuples j).mp hj'.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h0 ↦ ?_, hj'.2.1, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h0).1 with ⟨q, _, hq⟩
      exact hja.1 q hq
    · rw [← sum_booleanCube_eq_sum_tupleOddSupp, hja.2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleOddSupp j = S), ∏ q : Fin m, g (j q)) =
        (m.factorial : ℂ) * ∏ x ∈ S, g x := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    let F' : Finset (Fin m → BooleanCube n) := Finset.univ.filter fun j ↦
      (∀ q, j q ∈ insert 0 S) ∧ tupleMult j 0 = 0 ∧ ∀ x ∈ S, tupleMult j x = 1
    have hfeq : F.filter (fun j ↦ tupleOddSupp j = S) = F' := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, F', mem_annihTuples]
      constructor
      · rintro ⟨⟨⟨hne, _⟩, hc1, hc2⟩, rfl⟩
        have heven : tupleEvenSupp j = ∅ := Finset.card_eq_zero.mp hc2
        have hsupp : tupleSupp j = tupleOddSupp j := by
          rw [tupleSupp_eq_odd_union_even, heven, Finset.union_empty]
        refine ⟨fun q ↦ Finset.mem_insert_of_mem ?_, ?_, ?_⟩
        · rw [← hsupp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
        · rw [tupleMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _; exact hne q
        · refine eq_of_le_sum_eq_mul_card (fun x hx ↦ ?_) ?_
          · exact (mem_tupleSupp_iff_pos_mult j x).mp (hsupp ▸ hx)
          · rw [← hsupp, sum_tupleMult_eq, hsupp, hc1, one_mul]
      · rintro ⟨hrng, hm0, hm1⟩
        have hne : ∀ q, j q ≠ 0 := fun q hq0 ↦ by
          have hmem : q ∈ Finset.univ.filter (fun q ↦ j q = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0⟩
          rw [tupleMult_def, Finset.card_eq_zero] at hm0
          rw [hm0] at hmem; simp at hmem
        have hsupp : tupleSupp j = S := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
            exact (Finset.mem_insert.mp (hrng q)).resolve_left (hne q)
          · intro hx
            exact (mem_tupleSupp_iff_pos_mult j x).mpr (by rw [hm1 x hx]; omega)
        have hodd : tupleOddSupp j = S := by
          ext x; simp only [tupleOddSupp_def, Finset.mem_filter, hsupp]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [hm1 x h]⟩⟩
        have heven : tupleEvenSupp j = ∅ := by
          rw [tupleEvenSupp_def, Finset.filter_eq_empty_iff, hsupp]
          intro x hx; rw [hm1 x hx]; omega
        have hsum : ∑ q, j q = 0 := by
          rw [sum_booleanCube_eq_sum_tupleOddSupp, hodd, hS'.2.2]
        exact ⟨⟨⟨hne, hsum⟩, by rw [hodd, hS'.2.1], by rw [heven, Finset.card_empty]⟩, hodd⟩
    have hcard : F'.card = m.factorial := by
      have h := card_filter_single_mult_and_distinct (Nat.zero_le m) (0 : BooleanCube n) S
        hS'.1 (by simp [hS'.2.1])
      simpa only [Nat.sub_zero, Nat.choose_zero_right, one_mul] using h
    have hprod : ∀ j ∈ F', ∏ q : Fin m, g (j q) = ∏ x ∈ S, g x := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      have hne : ∀ q, j q ≠ 0 := fun q hq0 ↦ by
        have hmem : q ∈ Finset.univ.filter (fun q ↦ j q = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq0⟩
        have hm0 := hj'.2.1
        rw [tupleMult_def, Finset.card_eq_zero] at hm0
        rw [hm0] at hmem; simp at hmem
      have hsupp : tupleSupp j = S := by
        ext x; constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
          exact (Finset.mem_insert.mp (hj'.1 q)).resolve_left (hne q)
        · intro hx
          exact (mem_tupleSupp_iff_pos_mult j x).mpr (by rw [hj'.2.2 x hx]; omega)
      rw [prod_eq_prod_pow_tupleMult, hsupp]
      refine Finset.prod_congr rfl fun x hx ↦ by rw [hj'.2.2 x hx, pow_one]
    rw [hfeq, Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  congr 1
  rw [sum_nonDCSubsets_eq_sum_strict (fun S ↦ ∑ x ∈ S, x = 0) (fun S ↦ ∏ x ∈ S, g x)]
  refine Finset.sum_bij'
    (fun t _ ↦ t)
    (fun t _ ↦ t)
    (fun t ht ↦ by
      have ht' := Finset.mem_filter.mp ht
      have hts := (mem_strictNonDCTuples t).mp ht'.1
      rw [mem_annihStrictTuples]
      refine ⟨hts.1, hts.2, ?_⟩
      have himg : ∑ x ∈ Finset.univ.image t, x = ∑ i : Fin m, t i :=
        Finset.sum_image (fun a _ b _ h ↦ hts.2.injective h)
      rw [← himg]; exact ht'.2)
    (fun t ht ↦ by
      rw [mem_annihStrictTuples] at ht
      rw [Finset.mem_filter, mem_strictNonDCTuples]
      refine ⟨⟨ht.1, ht.2.1⟩, ?_⟩
      rw [Finset.sum_image (fun a _ b _ h ↦ ht.2.1.injective h)]
      exact ht.2.2)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun t ht ↦ by
      rw [Finset.mem_filter, mem_strictNonDCTuples] at ht
      exact Finset.prod_image (fun a _ b _ h ↦ ht.1.2.injective h))

end CombinatorialEngine

/-! ### Explicit $\mathbb{Z}_2^n$ Central Moments (`Eq:mu2_f_Z2n` and `Eq:mu3_f_Z2n`) -/

section SecondAndThirdCentralMoments

/-- Explicit grouped second central moment on $\mathbb{Z}_2^n$ (`Eq:mu2_f_Z2n`):
$\mu_2(\boldsymbol{f}) = \sum_{j \in \mathbb{Z}_2^n \setminus 0} \hat{f}_j^2$. -/
theorem centralMoment_two_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 2 f = ∑ j ∈ nonDC n, forwardDFT f j ^ 2 := by
  rw [centralMoment_eq_sum_annihTuples (by decide : 1 ≤ 2) f]
  have hfilt : annihTuples n 2 = (annihTuples n 2).filter
      (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 1) := by
    ext j; simp only [Finset.mem_filter, iff_self_and]
    intro hj
    have hja := (mem_annihTuples j).mp hj
    have hmod := tupleOddSupp_card_mod_two j
    have hle := card_tupleOddSupp_add_two_mul_evenSupp_le j
    have hne12 := tupleOddSupp_card_ne_one_two hja.1 hja.2
    have hpos : 0 < (tupleSupp j).card := Finset.card_pos.mpr
      ⟨j 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hsum_card : (tupleSupp j).card = (tupleOddSupp j).card + (tupleEvenSupp j).card := by
      rw [tupleSupp_eq_odd_union_even,
        Finset.card_union_of_disjoint (disjoint_tupleOddSupp_evenSupp j)]
    omega
  rw [hfilt]
  exact sum_annih_zero_one (by decide : 1 ≤ 2) (by decide : 2 % 2 = 0) (forwardDFT f)

/-- Fourier-pair form of `centralMoment_two_booleanCube`. -/
theorem IsFourierPair.centralMoment_two_booleanCube {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 2 f = ∑ j ∈ nonDC n, fHat j ^ 2 := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_two_booleanCube f

/-- Explicit grouped third central moment on $\mathbb{Z}_2^n$ (`Eq:mu3_f_Z2n`):
$\mu_3(\boldsymbol{f}) =
6 \sum_{k \oplus l \oplus m = 0,\, k < l < m \in \mathbb{Z}_2^n \setminus 0}
\hat{f}_k \hat{f}_l \hat{f}_m$. -/
theorem centralMoment_three_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 3 f =
      6 * ∑ t ∈ annihStrictTuples n 3,
        forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) := by
  rw [centralMoment_eq_sum_annihTuples (by decide : 1 ≤ 3) f]
  have hfilt : annihTuples n 3 = (annihTuples n 3).filter
      (fun j ↦ (tupleOddSupp j).card = 3 ∧ (tupleEvenSupp j).card = 0) := by
    ext j; simp only [Finset.mem_filter, iff_self_and]
    intro hj
    have hja := (mem_annihTuples j).mp hj
    have hmod := tupleOddSupp_card_mod_two j
    have hle := card_tupleOddSupp_add_two_mul_evenSupp_le j
    have hne12 := tupleOddSupp_card_ne_one_two hja.1 hja.2
    omega
  rw [hfilt, sum_annih_all_odd, show (Nat.factorial 3 : ℂ) = 6 by norm_num]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Fin.prod_univ_three, mul_assoc]

/-- Fourier-pair form of `centralMoment_three_booleanCube`. -/
theorem IsFourierPair.centralMoment_three_booleanCube {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 3 f =
      6 * ∑ t ∈ annihStrictTuples n 3, fHat (t 0) * fHat (t 1) * fHat (t 2) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_three_booleanCube f

end SecondAndThirdCentralMoments

end Papers.arxiv_2605_02248
