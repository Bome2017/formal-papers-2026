module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Rank Duality of
   Circulant Matrices from Primitive Roots", arXiv:2601.10757 (v1),
   https://arxiv.org/abs/2601.10757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10757.Defs
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.GaussSum.WeightedGaussSum.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Gauss Sums, Jacobi Sums, and First-Moment Evaluation

Formalizes Section 3 and the Appendix of Kenichi Takemura, *Rank Duality of Circulant Matrices
from Primitive Roots* (`arXiv:2601.10757v1`).

## Main declarations

- `gaussSum_one_eq_neg_one`, `gaussSum_ne_zero_of_all`, `norm_gaussSum_eq_sqrt_prime`:
  $G(1) = -1$, $G(\chi) \neq 0$ for every multiplicative character $\chi$, and
  $\|G(\chi)\| = \sqrt{p}$ for $\chi \neq 1$ (Section 3, line 112).
- `gaussSum_mul_eq_jacobiSum_mul_gaussSum`, `jacobiSum_eq_gaussSum_div`: the classical
  convolution identity $G(\chi) G(\psi) = J(\chi, \psi) G(\chi\psi)$ and
  $J(\chi, \psi) = G(\chi) G(\psi) / G(\chi\psi)$ for $\chi\psi \neq 1$ (Appendix Lemma and
  Equation (1)).
- `firstMoment_trivial`, `firstMoment_trivial_ne_zero`, `firstMoment_primRootChar_zero`,
  `firstMoment_primRootChar_zero_ne_zero`: $S(\chi_0) = p(p - 1)/2 \neq 0$ (Lemma 1(1)).
- `firstMoment_parity_eq`, `firstMoment_eq_zero_of_even`,
  `firstMoment_primRootChar_eq_zero_of_even`: parity reflection identity and vanishing
  $S(\chi_k) = 0$ for nontrivial even characters (Lemma 1(2), even case).
- `firstMoment_odd_eq_dirichletL`, `firstMoment_ne_zero_of_odd`,
  `firstMoment_primRootChar_ne_zero_of_odd`, `firstMoment_primRootChar_ne_zero_iff`:
  exact Dirichlet $L$-value evaluation $S(\chi) = \frac{i p}{\pi} G(\chi) L(1, \chi^{-1})$
  and nonvanishing $S(\chi_k) \neq 0$ for odd characters (Lemma 1(2), odd case).
- `lemma_gauss_odd_counterexample`, `lemma_gauss_odd_witness`,
  `not_forall_firstMoment_odd_eq_gauss_ratio`,
  `not_forall_jacobiSum_odd_eq_neg_char_gauss_ratio`: explicit $p = 5, g = 2, k = 1$
  counterexample, witness, and universal refutations showing both
  $S(\chi_1) \neq -G(\chi_1)G(\chi_1\rho)/G(\rho)$ and
  $J(\chi_1, \rho) \neq -\chi_1(-1) G(\chi_1)G(\chi_1\rho)/G(\rho)$.

## Source correspondence

- `main.tex` (Section 3, lines 94–198; Appendix, lines 354–433)

## Formalization notes

In `main.tex` (Lemma 1(2), lines 128, 186, 192), the odd-character first moment $S(\chi)$ is
written as $-G(\chi)G(\chi\rho)/G(\rho)$ via an intermediate Jacobi-sum identity. For
$p = 5, g = 2, k = 1$, $\|S(\chi_1)\|^2 = 10$ whereas
$\|-G(\chi_1)G(\chi_1\rho)/G(\rho)\|^2 = 5$, and
$J(\chi_1, \rho) = 1 + 2i \neq -\chi_1(-1) G(\chi_1)G(\chi_1\rho)/G(\rho)$ (formalized in
`lemma_gauss_odd_counterexample`, `lemma_gauss_odd_witness`,
`not_forall_firstMoment_odd_eq_gauss_ratio`, and
`not_forall_jacobiSum_odd_eq_neg_char_gauss_ratio`). The exact identity
$S(\chi) = \frac{i p}{\pi} G(\chi) L(1, \chi^{-1})$ is proved in `firstMoment_odd_eq_dirichletL`,
confirming $S(\chi) \neq 0$.
-/

public section

namespace Papers.arxiv_2601_10757

open Complex Finset ZMod AddChar MulChar

/-! ### Jacobi and Gauss sum relations (Equation (1) and Appendix Lemma) -/

section JacobiGauss

/-- **Appendix Lemma** (`main.tex:372–379`): for multiplicative characters $\chi, \psi$ on
$\mathbb{F}_p$ with $\chi\psi \neq 1$, $G(\chi) G(\psi) = J(\chi, \psi) G(\chi\psi)$ with
respect to the standard additive character $e_p(t) = \exp(2\pi i t / p)$. -/
theorem gaussSum_mul_eq_jacobiSum_mul_gaussSum {p : ℕ} [Fact p.Prime]
    {χ ψ : DirichletCharacter ℂ p} (hχψ : χ * ψ ≠ 1) :
    gaussSum χ ZMod.stdAddChar * gaussSum ψ ZMod.stdAddChar =
      jacobiSum χ ψ * gaussSum (χ * ψ) ZMod.stdAddChar := by
  rw [mul_comm (jacobiSum χ ψ)]
  exact (jacobiSum_mul_nontrivial hχψ ZMod.stdAddChar).symm

/-- Nonvanishing of the Gauss sum $G(\chi)$ for every nontrivial multiplicative character
$\chi \neq 1$ modulo $p$. -/
theorem gaussSum_ne_zero {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hcard : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    rw [ZMod.card]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  exact gaussSum_ne_zero_of_nontrivial hcard hχ (ZMod.isPrimitive_stdAddChar p)

/-- Evaluation of the Gauss sum at the trivial character (`main.tex:112`):
$G(1) = \sum_{x \in \mathbb{F}_p^\times} e_p(x) = -1$. -/
theorem gaussSum_one_eq_neg_one {p : ℕ} [Fact p.Prime] :
    gaussSum (1 : DirichletCharacter ℂ p) ZMod.stdAddChar = -1 := by
  have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) (1 : ZMod p)
    rw [_root_.one_apply] at h1
    exact one_ne_zero
      (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm))
  exact gaussSum_one_left hne

/-- **Section 3 (`main.tex:112`)**: $G(\chi) \neq 0$ for every multiplicative character
$\chi$ modulo $p$ (trivial or nontrivial). -/
theorem gaussSum_ne_zero_of_all {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_eq_neg_one]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero hχ

/-- Squared norm identity $G(\chi)\overline{G(\chi)} = p$ for nontrivial $\chi$ modulo $p$. -/
theorem gaussSum_mul_star_eq_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    gaussSum χ ZMod.stdAddChar * star (gaussSum χ ZMod.stdAddChar) = (p : ℂ) := by
  rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card]

private lemma normSq_gaussSum_eq_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    Complex.normSq (gaussSum χ ZMod.stdAddChar) = (p : ℝ) := by
  have h := congrArg Complex.re (gaussSum_mul_star_eq_prime hχ)
  simpa [Complex.mul_conj, Complex.ofReal_re] using h

/-- **Section 3 (`main.tex:112`)**: $\|G(\chi)\| = \sqrt{p}$ for every nontrivial multiplicative
character $\chi \neq 1$ modulo $p$. -/
theorem norm_gaussSum_eq_sqrt_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  have h := normSq_gaussSum_eq_prime hχ
  rw [Complex.normSq_eq_norm_sq] at h
  calc ‖gaussSum χ ZMod.stdAddChar‖
      = Real.sqrt (‖gaussSum χ ZMod.stdAddChar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt p := by rw [h]

/-- **Equation (1) & Appendix Lemma** (`main.tex:107–111, 372–379`): if $\chi, \psi$ are
multiplicative characters of $\mathbb{F}_p$ with $\chi\psi \neq 1$, then
$J(\chi, \psi) = G(\chi) G(\psi) / G(\chi\psi)$. -/
theorem jacobiSum_eq_gaussSum_div {p : ℕ} [Fact p.Prime]
    {χ ψ : DirichletCharacter ℂ p} (hχψ : χ * ψ ≠ 1) :
    jacobiSum χ ψ =
      gaussSum χ ZMod.stdAddChar * gaussSum ψ ZMod.stdAddChar /
        gaussSum (χ * ψ) ZMod.stdAddChar := by
  rw [eq_div_iff (gaussSum_ne_zero hχψ), gaussSum_mul_eq_jacobiSum_mul_gaussSum hχψ]

/-- Nonvanishing of $J(\chi, \psi)$ when $\chi, \psi, \chi\psi$ are all nontrivial. -/
theorem jacobiSum_ne_zero {p : ℕ} [Fact p.Prime]
    {χ ψ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    jacobiSum χ ψ ≠ 0 := by
  rw [jacobiSum_eq_gaussSum_div hχψ]
  exact div_ne_zero (mul_ne_zero (gaussSum_ne_zero hχ) (gaussSum_ne_zero hψ))
    (gaussSum_ne_zero hχψ)

end JacobiGauss

/-! ### First moment $S(\chi_k)$: trivial, even, and odd cases (Lemma 1) -/

section FirstMomentEvaluation

/-- **Lemma 1(1)** (`main.tex:122`): for the trivial character $\chi_0 = 1$,
$S(\chi_0) = \sum_{x=1}^{p-1} x = \frac{p(p - 1)}{2}$. -/
theorem firstMoment_trivial (p : ℕ) [Fact p.Prime] :
    firstMoment p (1 : DirichletCharacter ℂ p) = (p : ℂ) * ((p : ℂ) - 1) / 2 := by
  have hp : p.Prime := Fact.out
  rw [firstMoment_def]
  have hsum : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (x.val : ℂ) * (1 : DirichletCharacter ℂ p) x =
      ∑ i ∈ Finset.range p, (i : ℂ) := by
    rw [← Finset.sum_erase_add (Finset.range p) (fun i : ℕ ↦ (i : ℂ))
      (Finset.mem_range.mpr hp.pos)]
    simp only [Nat.cast_zero, add_zero]
    refine Finset.sum_nbij'
      (fun x ↦ x.val)
      (fun i ↦ (i : ZMod p))
      (fun x hx ↦ Finset.mem_erase.mpr
        ⟨(ZMod.val_pos.mpr (Finset.ne_of_mem_erase hx)).ne', Finset.mem_range.mpr (ZMod.val_lt x)⟩)
      (fun i hi ↦ by
        rw [Finset.mem_erase] at hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).mp h0
        have hlt : i < p := Finset.mem_range.mp hi.2
        exact hi.1 (Nat.eq_zero_of_dvd_of_lt hdvd hlt))
      (fun x _ ↦ ZMod.natCast_zmod_val x)
      (fun i hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_erase.mp hi).2))
      (fun x hx ↦ ?_)
    have hunit : IsUnit x := (Finset.ne_of_mem_erase hx).isUnit
    rw [MulChar.one_apply hunit, mul_one]
  rw [hsum]
  have hid : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) := Finset.sum_range_id_mul_two p
  have hidc : (∑ i ∈ Finset.range p, (i : ℂ)) * 2 = (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hid
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hidc
  linear_combination hidc / 2

/-- **Lemma 1(1), nonvanishing** (`main.tex:122`): $S(\chi_0) \neq 0$ for every prime $p$. -/
theorem firstMoment_trivial_ne_zero (p : ℕ) [Fact p.Prime] :
    firstMoment p (1 : DirichletCharacter ℂ p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [firstMoment_trivial]
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [sub_ne_zero]
  exact_mod_cast hp.ne_one

private lemma val_neg_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hp : p.Prime := Fact.out
  have h0 : (-x).val + x.val ≡ 0 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
  have hxlt : x.val < p := ZMod.val_lt x
  have hnxlt : (-x).val < p := ZMod.val_lt (-x)
  have hxpos : 0 < x.val := ZMod.val_pos.mpr hx
  have hnxpos : 0 < (-x).val := ZMod.val_pos.mpr (neg_ne_zero.mpr hx)
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  rcases eq_or_ne k 1 with rfl | hk1
  · omega
  have hk2 : 2 ≤ k := by omega
  nlinarith

/-- **Equation (3)** (`main.tex:153`): parity reflection identity
$(1 + \chi(-1)) S(\chi) = p\,\chi(-1) \sum_{x \in \mathbb{F}_p^\times} \chi(x)$
obtained from the involution $x \mapsto -x$ on $\mathbb{F}_p^\times$. -/
theorem firstMoment_parity_eq {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    (1 + χ (-1)) * firstMoment p χ =
      (p : ℂ) * χ (-1) * ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ x := by
  have hinv : firstMoment p χ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ((p : ℂ) - (x.val : ℂ)) * (χ (-1) * χ x) := by
    rw [firstMoment_def]
    refine Finset.sum_nbij'
      (fun x ↦ -x)
      (fun x ↦ -x)
      (fun x hx ↦ Finset.mem_erase.mpr
        ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hx), Finset.mem_univ _⟩)
      (fun x hx ↦ Finset.mem_erase.mpr
        ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase hx), Finset.mem_univ _⟩)
      (fun x _ ↦ neg_neg x)
      (fun x _ ↦ neg_neg x)
      (fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hval : ((-x).val : ℂ) = (p : ℂ) - (x.val : ℂ) := by
      rw [val_neg_of_ne_zero hx0, Nat.cast_sub (ZMod.val_lt x).le]
    have hneg1 : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul]
      simp
    rw [hval, ← neg_one_mul x, map_mul]
    calc (x.val : ℂ) * χ x
        = (x.val : ℂ) * (1 * χ x) := by ring
      _ = (x.val : ℂ) * ((χ (-1) * χ (-1)) * χ x) := by rw [hneg1]
      _ = ((p : ℂ) - ((p : ℂ) - (x.val : ℂ))) * (χ (-1) * (χ (-1) * χ x)) := by ring
  have hexpand :
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ((p : ℂ) - (x.val : ℂ)) * (χ (-1) * χ x) =
      (p : ℂ) * χ (-1) * ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ x -
        χ (-1) * firstMoment p χ := by
    have hterm (x : ZMod p) :
        ((p : ℂ) - (x.val : ℂ)) * (χ (-1) * χ x) =
        (p : ℂ) * χ (-1) * χ x - χ (-1) * ((x.val : ℂ) * χ x) := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← firstMoment_def]
  rw [hexpand] at hinv
  linear_combination hinv

/-- **Lemma 1(2), even case** (`main.tex:127, 155–160`): for every nontrivial even Dirichlet
character $\chi \neq 1$ modulo $p$ ($\chi(-1) = 1$), the first moment vanishes: $S(\chi) = 0$. -/
theorem firstMoment_eq_zero_of_even {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (heven : χ.Even) :
    firstMoment p χ = 0 := by
  have hp : p.Prime := Fact.out
  have hsum0 : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ x = 0 := by
    have htot : ∑ x : ZMod p, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    rw [← Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod p)),
      χ.map_zero' hp.ne_one, zero_add] at htot
    exact htot
  have hpar := firstMoment_parity_eq χ
  rw [heven, hsum0] at hpar
  linear_combination hpar / 2

/-- **Lemma 1(2), even case for $\chi_k$**: for an odd prime $p$, $k \neq 0$, and $k$ even,
$S(\chi_k) = 0$. -/
theorem firstMoment_primRootChar_eq_zero_of_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) {k : Fin (p - 1)}
    (hk0 : (k : ℕ) ≠ 0) (hkeven : Even (k : ℕ)) :
    firstMoment p (primRootChar p hg k) = 0 :=
  firstMoment_eq_zero_of_even
    (mt (primRootChar_eq_one_iff hg k).mp hk0)
    ((primRootChar_even_iff hp2 hg k).mpr hkeven)

private lemma weightedGaussSum_one_eq_mul_firstMoment {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    PaperLib.DirichletCharacter.weightedGaussSum 1 χ⁻¹ =
      (1 / (p : ℂ)) * gaussSum χ⁻¹ ZMod.stdAddChar * firstMoment p χ := by
  have hp : p.Prime := Fact.out
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  rw [PaperLib.DirichletCharacter.weightedGaussSum_eq_sum_Icc_sub_one hχinv]
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (p - 1)) :
      ((j : ℂ) / p) ^ 1 * PaperLib.DirichletCharacter.gaussSumAt χ⁻¹ j =
      (1 / (p : ℂ)) * gaussSum χ⁻¹ ZMod.stdAddChar * ((j : ℂ) * χ (j : ZMod p)) := by
    rw [Finset.mem_Icc] at hj
    have hjne : (j : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
      have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
      omega
    set u : (ZMod p)ˣ := Units.mk0 (j : ZMod p) hjne
    have hu : (u : ZMod p) = (j : ZMod p) := rfl
    rw [pow_one, PaperLib.DirichletCharacter.gaussSumAt_natCast, ← hu,
      gaussSum_mulShift_eq χ⁻¹ ZMod.stdAddChar u, inv_inv, hu]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [firstMoment_def]
  refine Finset.sum_nbij'
    (fun j ↦ (j : ZMod p))
    (fun x ↦ x.val)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
      have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd
      omega)
    (fun x hx ↦ Finset.mem_Icc.mpr
      ⟨ZMod.val_pos.mpr (Finset.ne_of_mem_erase hx), Nat.le_sub_one_of_lt (ZMod.val_lt x)⟩)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ZMod.val_natCast_of_lt (by omega))
    (fun x _ ↦ ZMod.natCast_zmod_val x)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [ZMod.val_natCast_of_lt (by omega)])

/-- **Corrected Lemma 1(2) identity for odd characters**: for any odd Dirichlet character $\chi$
modulo $p$,
$$S(\chi) = \frac{i \, p}{\pi} \, G(\chi) \, L(1, \chi^{-1}).$$ -/
theorem firstMoment_odd_eq_dirichletL {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hodd : χ.Odd) :
    firstMoment p χ =
      Complex.I * (p : ℂ) / (Real.pi : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1 := by
  have hp : p.Prime := Fact.out
  have hχ : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hodd_val : χ (-1) = -1 := hodd
  have hodd_inv : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply', inv_neg_one, hodd_val]
  have hL := PaperLib.DirichletCharacter.LFunction_one_of_odd hodd_inv
  rw [weightedGaussSum_one_eq_mul_firstMoment hχ] at hL
  have hprod : gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = -(p : ℂ) := by
    have hcard := gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p)
    rw [ZMod.card, gaussSum_inv_right, MulChar.inv_apply', _root_.inv_neg_one, hodd_val] at hcard
    norm_num at hcard
    linear_combination -hcard
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc firstMoment p χ
      = (1 / (p : ℂ)) * (-(gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar)) *
          firstMoment p χ := by rw [hprod]; field_simp [hpc]
    _ = -((p : ℂ) / (Complex.I * Real.pi)) * gaussSum χ ZMod.stdAddChar *
          (Complex.I * Real.pi / (p : ℂ) * ((1 / (p : ℂ)) * gaussSum χ⁻¹ ZMod.stdAddChar *
            firstMoment p χ)) := by
        field_simp [hpc, hpic, Complex.I_ne_zero]
    _ = -((p : ℂ) / (Complex.I * Real.pi)) * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1 := by
        rw [← hL]
    _ = Complex.I * (p : ℂ) / (Real.pi : ℂ) * gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1 := by
        field_simp [hpic, Complex.I_ne_zero]
        rw [Complex.I_sq]
        ring

/-- **Lemma 1(2), odd case nonvanishing** (`main.tex:131, 194`): for every odd Dirichlet character
$\chi$ modulo $p$, the first moment is nonzero: $S(\chi) \neq 0$. -/
theorem firstMoment_ne_zero_of_odd {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hodd : χ.Odd) :
    firstMoment p χ ≠ 0 := by
  have hχ : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hodd_val : χ (-1) = -1 := hodd
  have hodd_inv : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply', inv_neg_one, hodd_val]
  have hL := PaperLib.DirichletCharacter.LFunction_one_of_odd hodd_inv
  rw [weightedGaussSum_one_eq_mul_firstMoment hχ, ← mul_assoc] at hL
  have hLne : χ⁻¹.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχinv
  rw [hL] at hLne
  exact right_ne_zero_of_mul hLne

/-- **Lemma 1(2), parity characterization (`main.tex:131`)**: for any nontrivial Dirichlet
character $\chi \neq 1$ modulo $p$, $S(\chi) = 0$ if and only if $\chi$ is even. -/
theorem firstMoment_eq_zero_iff_even_of_ne_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    firstMoment p χ = 0 ↔ χ.Even := by
  refine ⟨fun h0 ↦ ?_, firstMoment_eq_zero_of_even hχ⟩
  rcases DirichletCharacter.even_or_odd χ with heven | hodd
  · exact heven
  · exact absurd h0 (firstMoment_ne_zero_of_odd hodd)

/-- **Lemma 1(2), parity characterization (`main.tex:131`)**: for any nontrivial Dirichlet
character $\chi \neq 1$ modulo $p$, $S(\chi) \neq 0$ if and only if $\chi$ is odd. -/
theorem firstMoment_ne_zero_iff_odd_of_ne_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    firstMoment p χ ≠ 0 ↔ χ.Odd := by
  refine ⟨fun hne ↦ ?_, firstMoment_ne_zero_of_odd⟩
  rcases DirichletCharacter.even_or_odd χ with heven | hodd
  · exact absurd (firstMoment_eq_zero_of_even hχ heven) hne
  · exact hodd

/-- **Lemma 1(2), odd case for $\chi_k$**: for an odd prime $p$ and odd $k$, $S(\chi_k) \neq 0$. -/
theorem firstMoment_primRootChar_ne_zero_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) {k : Fin (p - 1)} (hkodd : Odd (k : ℕ)) :
    firstMoment p (primRootChar p hg k) ≠ 0 :=
  firstMoment_ne_zero_of_odd ((primRootChar_odd_iff hp2 hg k).mpr hkodd)

/-- Complete nonvanishing criterion for $S(\chi_k)$ ($0 \le k \le p - 2$, $p$ odd prime):
$S(\chi_k) \neq 0$ if and only if $k = 0$ or $k$ is odd. -/
theorem firstMoment_primRootChar_ne_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    firstMoment p (primRootChar p hg k) ≠ 0 ↔ (k : ℕ) = 0 ∨ Odd (k : ℕ) := by
  constructor
  · intro hne
    by_cases hk0 : (k : ℕ) = 0
    · exact Or.inl hk0
    · refine Or.inr ?_
      rw [← Nat.not_even_iff_odd]
      intro heven
      exact hne (firstMoment_primRootChar_eq_zero_of_even hp2 hg hk0 heven)
  · rintro (hk0 | hkodd)
    · have hkeq : k = ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ := Fin.ext hk0
      rw [hkeq, primRootChar_zero_eq_one]
      exact firstMoment_trivial_ne_zero p
    · exact firstMoment_primRootChar_ne_zero_of_odd hp2 hg hkodd

/-- **Lemma 1(1), for $\chi_0$**: for any primitive root $g \in \mathbb{F}_p^\times$,
$S(\chi_0) = \frac{p(p - 1)}{2}$. -/
theorem firstMoment_primRootChar_zero {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    firstMoment p (primRootChar p hg ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) =
      (p : ℂ) * ((p : ℂ) - 1) / 2 := by
  rw [primRootChar_zero_eq_one]
  exact firstMoment_trivial p

/-- **Lemma 1(1), nonvanishing for $\chi_0$**: for any primitive root $g \in \mathbb{F}_p^\times$,
$S(\chi_0) \neq 0$. -/
theorem firstMoment_primRootChar_zero_ne_zero {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    firstMoment p (primRootChar p hg ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) ≠ 0 := by
  rw [primRootChar_zero_eq_one]
  exact firstMoment_trivial_ne_zero p

end FirstMomentEvaluation

/-! ### Counterexample to the closed-form Gauss-sum ratio in Lemma 1(2) -/

section LemmaGaussCounterexample

/-- The residue class $2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ is a primitive root modulo $5$. -/
theorem isPrimitiveRoot_two_mod_five :
    IsPrimitiveRoot (⟨2, 3, rfl, rfl⟩ : (ZMod 5)ˣ) 4 := by
  let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : l % 4 < 4 := Nat.mod_lt l (by decide)
  have hpow : g ^ (l % 4) = 1 := by
    have h4 : g ^ 4 = 1 := by decide
    have hdecomp : g ^ l = g ^ (l % 4) * (g ^ 4) ^ (l / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hdecomp, h4, one_pow, mul_one] at hl
    exact hl
  have hrem : l % 4 = 0 := by
    have h0 : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    rcases h0 with h | h | h | h
    · exact h
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
  exact Nat.dvd_of_mod_eq_zero hrem

private lemma exp_pi_mul_I_div_two :
    Complex.exp ((Real.pi : ℂ) * Complex.I / 2) = Complex.I := by
  have h : (Real.pi : ℂ) * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **Counterexample to the odd-character closed-form ratio (`main.tex:128, 186, 192`)**:
for $p = 5$, primitive root $g = 2 \in \mathbb{F}_5^\times$, odd character $\chi_1$, and quadratic
character $\rho = \chi_2$, $S(\chi_1) = -3 - i$ has squared modulus $10$, whereas
$-G(\chi_1)G(\chi_1\rho)/G(\rho)$ has squared modulus $5$, so
$S(\chi_1) \neq -G(\chi_1)G(\chi_1\rho)/G(\rho)$. -/
theorem lemma_gauss_odd_counterexample :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
    let hg : IsPrimitiveRoot g 4 := isPrimitiveRoot_two_mod_five
    let χ₁ := primRootChar 5 hg ⟨1, by decide⟩
    let ρ := primRootChar 5 hg ⟨2, by decide⟩
    firstMoment 5 χ₁ ≠
      -(gaussSum χ₁ ZMod.stdAddChar * gaussSum (χ₁ * ρ) ZMod.stdAddChar /
        gaussSum ρ ZMod.stdAddChar) := by
  dsimp only
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
  let hg : IsPrimitiveRoot g 4 := isPrimitiveRoot_two_mod_five
  let χ₁ := primRootChar 5 hg ⟨1, by decide⟩
  let ρ := primRootChar 5 hg ⟨2, by decide⟩
  have hχ₁_ne : χ₁ ≠ 1 := by
    rw [ne_eq, primRootChar_eq_one_iff]
    decide
  have hρ_ne : ρ ≠ 1 := by
    rw [ne_eq, primRootChar_eq_one_iff]
    decide
  have hχ₁ρ_ne : χ₁ * ρ ≠ 1 := by
    intro h1
    have hval := congrFun (congrArg DFunLike.coe h1) (g : ZMod 5)
    have hpow1 : (g : ZMod 5) = ((g ^ 1 : (ZMod 5)ˣ) : ZMod 5) := by simp
    rw [MulChar.mul_apply, MulChar.one_apply g.isUnit, hpow1, primRootChar_apply_pow,
      primRootChar_apply_pow] at hval
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((⟨1, by decide⟩ : Fin 4) : ℕ) * (1 : ℕ) /
          ((5 - 1 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((⟨2, by decide⟩ : Fin 4) : ℕ) * (1 : ℕ) /
          ((5 - 1 : ℕ) : ℂ)) =
        Complex.exp (Real.pi * Complex.I + Real.pi * Complex.I / 2) := by
      rw [← Complex.exp_add]
      congr 1
      norm_num
      ring
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_mul_I_div_two] at hval
    have him := congrArg Complex.im hval
    norm_num at him
  have hS : firstMoment 5 χ₁ = -3 - Complex.I := by
    rw [firstMoment_eq_sum_primRootSeq hg, Fin.sum_univ_four]
    have ha0 : primRootSeq 5 g 0 = 1 := by decide
    have ha1 : primRootSeq 5 g 1 = 2 := by decide
    have ha2 : primRootSeq 5 g 2 = 4 := by decide
    have ha3 : primRootSeq 5 g 3 = 3 := by decide
    rw [ha0, ha1, ha2, ha3, primRootChar_apply_pow, primRootChar_apply_pow,
      primRootChar_apply_pow, primRootChar_apply_pow]
    have h0 : ((0 : Fin 4) : ℕ) = 0 := by decide
    have h1 : ((1 : Fin 4) : ℕ) = 1 := by decide
    have h2 : ((2 : Fin 4) : ℕ) = 2 := by decide
    have h3 : ((3 : Fin 4) : ℕ) = 3 := by decide
    simp only [h0, h1, h2, h3]
    push_cast
    have e0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 0 / 4) = 1 := by
      norm_num [Complex.exp_zero]
    have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 1 / 4) = Complex.I := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 1 / 4 = Real.pi * Complex.I / 2 := by ring
      rw [this, exp_pi_mul_I_div_two]
    have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 2 / 4) = -1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 2 / 4 = Real.pi * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    have e3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 3 / 4) = -Complex.I := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 3 / 4 =
          Real.pi * Complex.I + Real.pi * Complex.I / 2 := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_mul_I_div_two]
      ring
    rw [e0, e1, e2, e3]
    ring
  intro heq
  have hnorm_lhs : Complex.normSq (firstMoment 5 χ₁) = 10 := by
    rw [hS, show (-3 : ℂ) - Complex.I = (-3 : ℝ) + (-1 : ℝ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    norm_num
  have hnorm_rhs : Complex.normSq
      (-(gaussSum χ₁ ZMod.stdAddChar * gaussSum (χ₁ * ρ) ZMod.stdAddChar /
        gaussSum ρ ZMod.stdAddChar)) = 5 := by
    rw [Complex.normSq_neg, map_div₀, map_mul, normSq_gaussSum_eq_prime hχ₁_ne,
      normSq_gaussSum_eq_prime hχ₁ρ_ne, normSq_gaussSum_eq_prime hρ_ne]
    norm_num
  have hcongr := congrArg Complex.normSq heq
  rw [hnorm_lhs, hnorm_rhs] at hcongr
  norm_num at hcongr

/-- **Complete witness for the odd-character discrepancy (`main.tex:128, 186, 192`)**:
for $p = 5$, primitive root $g = 2 \in \mathbb{F}_5^\times$, odd character $\chi_1$, and quadratic
character $\rho = \chi_2$, confirms (a) $\chi_1$ is odd, (b) $\rho$ is the unique nontrivial
quadratic character modulo $5$, (c) $S(\chi_1) \neq -G(\chi_1)G(\chi_1\rho)/G(\rho)$
(`main.tex:128, 192`), and (d) $J(\chi_1, \rho) \neq -\chi_1(-1) G(\chi_1)G(\chi_1\rho)/G(\rho)$
(`main.tex:186`). -/
theorem lemma_gauss_odd_witness :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
    let hg : IsPrimitiveRoot g 4 := isPrimitiveRoot_two_mod_five
    let χ₁ := primRootChar 5 hg ⟨1, by decide⟩
    let ρ := primRootChar 5 hg ⟨2, by decide⟩
    χ₁.Odd ∧ (ρ ≠ 1 ∧ ρ ^ 2 = 1) ∧
      firstMoment 5 χ₁ ≠
        -(gaussSum χ₁ ZMod.stdAddChar * gaussSum (χ₁ * ρ) ZMod.stdAddChar /
          gaussSum ρ ZMod.stdAddChar) ∧
      jacobiSum χ₁ ρ ≠
        -(χ₁ (-1)) *
          (gaussSum χ₁ ZMod.stdAddChar * gaussSum (χ₁ * ρ) ZMod.stdAddChar /
            gaussSum ρ ZMod.stdAddChar) := by
  dsimp only
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
  let hg : IsPrimitiveRoot g 4 := isPrimitiveRoot_two_mod_five
  let χ₁ := primRootChar 5 hg ⟨1, by decide⟩
  let ρ := primRootChar 5 hg ⟨2, by decide⟩
  have hχ₁_odd : χ₁.Odd :=
    (primRootChar_odd_iff (by decide) hg ⟨1, by decide⟩).mpr (by decide)
  have hχ₁_ne : χ₁ ≠ 1 := by
    rw [ne_eq, primRootChar_eq_one_iff]
    decide
  have hρ_ne : ρ ≠ 1 := by
    rw [ne_eq, primRootChar_eq_one_iff]
    decide
  have hex : ∀ u : (ZMod 5)ˣ, ∃ j : ℕ, g ^ j = u := by
    intro u
    have hu : u = g ^ 0 ∨ u = g ^ 1 ∨ u = g ^ 2 ∨ u = g ^ 3 := by revert u; decide
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hρ_sq : ρ ^ 2 = 1 := by
    ext u
    obtain ⟨j, rfl⟩ := hex u
    rw [sq, MulChar.mul_apply, MulChar.one_apply (Units.isUnit _), primRootChar_apply_pow,
      ← Complex.exp_add]
    push_cast
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 2 * (j : ℂ) / 4 +
        2 * (Real.pi : ℂ) * Complex.I * 2 * (j : ℂ) / 4 =
        (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  refine ⟨hχ₁_odd, ⟨hρ_ne, hρ_sq⟩, lemma_gauss_odd_counterexample, ?_⟩
  have hχ₁_sq : χ₁ * χ₁ = ρ := by
    ext u
    obtain ⟨j, rfl⟩ := hex u
    rw [MulChar.mul_apply, primRootChar_apply_pow, primRootChar_apply_pow, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hχ₁ρ_inv : χ₁ * ρ = χ₁⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    calc (χ₁ * ρ) * χ₁ = (χ₁ * χ₁) * ρ := by rw [mul_assoc, mul_comm ρ χ₁, ← mul_assoc]
      _ = ρ * ρ := by rw [hχ₁_sq]
      _ = ρ ^ 2 := (sq ρ).symm
      _ = 1 := hρ_sq
  have hχ₁_neg1 : χ₁ (-1) = -1 := hχ₁_odd
  have hprod : gaussSum χ₁ ZMod.stdAddChar * gaussSum (χ₁ * ρ) ZMod.stdAddChar = -5 := by
    rw [hχ₁ρ_inv]
    have hcard := gaussSum_mul_gaussSum_eq_card hχ₁_ne (ZMod.isPrimitive_stdAddChar 5)
    rw [ZMod.card, gaussSum_inv_right, MulChar.inv_apply', _root_.inv_neg_one, hχ₁_neg1] at hcard
    norm_num at hcard
    linear_combination -hcard
  have hρ_inv : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hρ_sq)
  have hρ_neg1 : ρ (-1) = 1 :=
    (primRootChar_even_iff (by decide) hg ⟨2, by decide⟩).mpr (by decide)
  have hρ_sq_gauss : gaussSum ρ ZMod.stdAddChar ^ 2 = 5 := by
    have hcard := gaussSum_mul_gaussSum_eq_card hρ_ne (ZMod.isPrimitive_stdAddChar 5)
    rw [ZMod.card, hρ_inv, gaussSum_inv_right, hρ_neg1] at hcard
    norm_num at hcard
    linear_combination hcard
  have hJ : jacobiSum χ₁ ρ = 1 + 2 * Complex.I := by
    have hs : (Finset.univ : Finset (ZMod 5)) \ {0, 1} = {2, 3, 4} := by decide
    rw [jacobiSum_eq_sum_sdiff, hs, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h12 : (1 - 2 : ZMod 5) = 4 := by decide
    have h13 : (1 - 3 : ZMod 5) = 3 := by decide
    have h14 : (1 - 4 : ZMod 5) = 2 := by decide
    have hg1 : (2 : ZMod 5) = ((g ^ 1 : (ZMod 5)ˣ) : ZMod 5) := by decide
    have hg2 : (4 : ZMod 5) = ((g ^ 2 : (ZMod 5)ˣ) : ZMod 5) := by decide
    have hg3 : (3 : ZMod 5) = ((g ^ 3 : (ZMod 5)ˣ) : ZMod 5) := by decide
    rw [h12, h13, h14, hg1, hg2, hg3,
      primRootChar_apply_pow, primRootChar_apply_pow, primRootChar_apply_pow,
      primRootChar_apply_pow, primRootChar_apply_pow, primRootChar_apply_pow]
    push_cast
    have e11 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 1 / 4) = Complex.I := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 1 / 4 = Real.pi * Complex.I / 2 := by ring
      rw [this, exp_pi_mul_I_div_two]
    have e12 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 2 / 4) = -1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 2 / 4 = Real.pi * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    have e13 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 1 * 3 / 4) = -Complex.I := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 1 * 3 / 4 =
          Real.pi * Complex.I + Real.pi * Complex.I / 2 := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, exp_pi_mul_I_div_two]
      ring
    have e21 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2 * 1 / 4) = -1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 2 * 1 / 4 = Real.pi * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    have e22 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2 * 2 / 4) = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 2 * 2 / 4 = 2 * Real.pi * Complex.I := by ring
      rw [this, Complex.exp_two_pi_mul_I]
    have e23 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2 * 3 / 4) = -1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * 2 * 3 / 4 =
          2 * Real.pi * Complex.I + Real.pi * Complex.I := by ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [e11, e12, e13, e21, e22, e23]
    ring
  intro heqJ
  rw [hJ, hχ₁_neg1, hprod] at heqJ
  have hGρ_ne : gaussSum ρ ZMod.stdAddChar ≠ 0 := gaussSum_ne_zero hρ_ne
  have hlin : (1 + 2 * Complex.I) * gaussSum ρ ZMod.stdAddChar = -5 := by
    have h1 : (1 + 2 * Complex.I) * gaussSum ρ ZMod.stdAddChar =
        -(-1 : ℂ) * (-5 / gaussSum ρ ZMod.stdAddChar) * gaussSum ρ ZMod.stdAddChar := by
      rw [← heqJ]
    rw [h1]
    field_simp [hGρ_ne]
  have hsq_eq := congrArg (fun z : ℂ ↦ z ^ 2) hlin
  rw [mul_pow, hρ_sq_gauss] at hsq_eq
  have him := congrArg Complex.im hsq_eq
  simp [sq] at him

/-- **Universal refutation of the first-moment formula in Lemma 1(2) (`main.tex:128, 192`)**:
it is false that $S(\chi_k) = -G(\chi_k) G(\chi_k \rho) / G(\rho)$ holds for all odd primes $p$,
primitive roots $g$, odd $k \neq 0$, and nontrivial quadratic characters $\rho$ modulo $p$. -/
theorem not_forall_firstMoment_odd_eq_gauss_ratio :
    ¬ (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ) (hg : IsPrimitiveRoot g (p - 1)),
      ∀ (k : Fin (p - 1)), (k : ℕ) ≠ 0 → Odd (k : ℕ) →
        ∀ (ρ : DirichletCharacter ℂ p), ρ ≠ 1 → ρ ^ 2 = 1 →
          firstMoment p (primRootChar p hg k) =
            -(gaussSum (primRootChar p hg k) ZMod.stdAddChar *
              gaussSum (primRootChar p hg k * ρ) ZMod.stdAddChar /
              gaussSum ρ ZMod.stdAddChar)) := by
  intro hall
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨_, ⟨hρ_ne, hρ_sq⟩, hneS, _⟩ := lemma_gauss_odd_witness
  exact hneS (hall 5 (by decide) ⟨2, 3, rfl, rfl⟩ isPrimitiveRoot_two_mod_five
    ⟨1, by decide⟩ (by decide) (by decide)
    (primRootChar 5 isPrimitiveRoot_two_mod_five ⟨2, by decide⟩) hρ_ne hρ_sq)

/-- **Universal refutation of the Jacobi-sum formula in Lemma 1(2) (`main.tex:186`)**:
it is false that $J(\chi_k, \rho) = -\chi_k(-1) G(\chi_k) G(\chi_k \rho) / G(\rho)$ holds for all
odd primes $p$, primitive roots $g$, odd $k \neq 0$, and nontrivial quadratic characters $\rho$
modulo $p$. -/
theorem not_forall_jacobiSum_odd_eq_neg_char_gauss_ratio :
    ¬ (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ) (hg : IsPrimitiveRoot g (p - 1)),
      ∀ (k : Fin (p - 1)), (k : ℕ) ≠ 0 → Odd (k : ℕ) →
        ∀ (ρ : DirichletCharacter ℂ p), ρ ≠ 1 → ρ ^ 2 = 1 →
          jacobiSum (primRootChar p hg k) ρ =
            -(primRootChar p hg k (-1)) *
              (gaussSum (primRootChar p hg k) ZMod.stdAddChar *
                gaussSum (primRootChar p hg k * ρ) ZMod.stdAddChar /
                gaussSum ρ ZMod.stdAddChar)) := by
  intro hall
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨_, ⟨hρ_ne, hρ_sq⟩, _, hneJ⟩ := lemma_gauss_odd_witness
  exact hneJ (hall 5 (by decide) ⟨2, 3, rfl, rfl⟩ isPrimitiveRoot_two_mod_five
    ⟨1, by decide⟩ (by decide) (by decide)
    (primRootChar 5 isPrimitiveRoot_two_mod_five ⟨2, by decide⟩) hρ_ne hρ_sq)

end LemmaGaussCounterexample

end Papers.arxiv_2601_10757
