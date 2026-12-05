module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iana Vranesko, "A counterexample to the
   Gowers $U^k$ uncertainty conjecture for $k\ge 6$", arXiv:2609.06531v1,
   https://arxiv.org/abs/2609.06531v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GowersUncertainty.Uncertainty

/-!
# Surviving Cases, Sharp Gowers Exponents, and $U^3$ Self-Duality

Formalization under standard Lean axioms of Section 4 ("What remains") of Iana Vranesko,
*A counterexample to the Gowers $U^k$ uncertainty conjecture for $k \ge 6$*
(`arXiv:2609.06531v1`, `Gowers_Counterexample_k6.tex`).

After the two-point difference counterexample refutes the Gowers $U^k$ uncertainty conjecture for
$k \ge 6$ while $k = 2$ holds unconditionally by the additive energy uncertainty principle, three
themes govern the surviving orders $2 \le k \le 5$ and the global exponent problem:

1. **Restricted uncertainty and equality rigidity (`2 ≤ k ≤ 5`)**: eliminating the signal $f$ via
   the minimum Fourier support weight $m(\Sigma)$ yields the purely combinatorial reformulation
   $(N^d / m(\Sigma))^{k+1} \le T_k(\Sigma)$. We formalize the literal signal-level reading of the
   restricted conjecture (`Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`), refute it at
   every order $k$ via the explicit full-support signal $f = 2\delta_0 + \delta_1 + \delta_2$ on
   $\mathrm{Fin}\, 1 \to \mathbb{Z}/3\mathbb{Z}$
   (`Papers.arxiv_2609_06531.cosetFourierNonExtremalSignal`), and establish both repaired
   formulations (`Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture` and
   `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`), proving their equivalence
   across all orders $k$ and proving both unconditionally at $k = 2$.
2. **The sharp Gowers uncertainty exponent sequence $(e_k)$**: we define
   `Papers.arxiv_2609_06531.sharpGowersExponent` as the supremum of admissible uncertainty
   exponents at order $k$, prove nonemptiness, boundedness above by $2^k / (k + 1)$, and attainment
   (`IsGreatest`) via closedness of the admissibility locus, deduce $1 \le e_k \le 2^k / (k + 1)$,
   monotonicity in $k$, exact evaluations $e_1 = 1$ and $e_2 = 4 / 3$, and characterize equality
   $e_k = 2^k / (k + 1)$ by `ZMod.GowersUncertaintyConjectureAt k`.
3. **Structural $U^3$ Fourier self-duality**: we formalize the signed hypercube automorphism
   carrying the dual phase subgroup $L_k$ onto the hypercube annihilator $H_k^\perp$, show that
   $\|\widehat{f}\|_{U^2}^4 / \|f\|_{U^2}^4$ is non-constant across nonzero signals whenever
   $N \ge 2$ and $d \ge 1$, and prove the Fourier self-dual reformulations of the $k = 3$
   conjecture (`Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual` and
   `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_prodDFT_indicator`).

## Main declarations

* `Papers.arxiv_2609_06531.one_eq_mul_gowersNorm_indicator_rpow_iff_cubeCount`,
  `Papers.arxiv_2609_06531.coset_minFourierWeight_maxCosetCard_cubeCount_eq`: pointwise equality
  bridge to $k$-cube counts and coincidence of $c(\Sigma)$, $N^d / m(\Sigma)$, and $|\Sigma|$ on
  additive cosets.
* `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjectureAt`,
  `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.cosetFourierNonExtremalSignal`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjectureAt`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjecture`: literal signal-level reading of
  the restricted conjecture and its refutation on `Fin 1 → ZMod 3`.
* `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyAt.restrictedSetUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt.restrictedSignalUncertaintyAt`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_iff_restrictedSetUncertaintyAt`: set-level
  and signal-level repaired restricted conjectures, their equivalence, and unconditional proofs at
  $k = 2$.
* `Papers.arxiv_2609_06531.sharpGowersExponent`,
  `Papers.arxiv_2609_06531.nonempty_gowersUncertaintyExponents`,
  `Papers.arxiv_2609_06531.bddAbove_gowersUncertaintyExponents`,
  `Papers.arxiv_2609_06531.isGreatest_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.hasGowersUncertaintyExponent_iff_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.zero_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.one_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_mono`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_le_two_pow_div_succ`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_two`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_eq_two_pow_div_succ_iff`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_iff`: sharp Gowers uncertainty
  exponent theory.
* `Papers.arxiv_2609_06531.cubeSignedEquiv`, `Papers.arxiv_2609_06531.cubeSubgroupOrtho`,
  `Papers.arxiv_2609_06531.map_cubeSignedEquiv_dualCubeSubgroup`,
  `Papers.arxiv_2609_06531.card_cubeSubgroupOrtho`,
  `Papers.arxiv_2609_06531.exists_gowersNorm_two_prodDFT_pow_four_div_ne`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_prodDFT_indicator`: hypercube
  annihilator duality, $U^2$ ratio non-constancy, and $k = 3$ Fourier self-dual reformulations.

## Source correspondence

`Gowers_Counterexample_k6.tex` (`arXiv:2609.06531v1`, Section 4):
* `\label{sec:survives}`, `\label{eq:reform}`:
  `Papers.arxiv_2609_06531.one_eq_mul_gowersNorm_indicator_rpow_iff_cubeCount`,
  `Papers.arxiv_2609_06531.coset_minFourierWeight_maxCosetCard_cubeCount_eq`, and
  `ZMod.gowersUncertaintyConjectureAt_iff_minFourierWeight`,
  `ZMod.minFourierWeight_pow_le_cubeCount_of_le_maxCosetCard`.
* `\label{conj:restricted}`:
  `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjectureAt`,
  `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.cosetFourierNonExtremalSignal`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjectureAt`,
  `Papers.arxiv_2609_06531.not_literalRestrictedSignalConjecture`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSetUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt.gowersUncertaintyConjectureAt`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture.gowersUncertaintyConjectureAt`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_two`,
  `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyAt.restrictedSetUncertaintyAt`,
  `Papers.arxiv_2609_06531.RestrictedSetUncertaintyAt.restrictedSignalUncertaintyAt`,
  `Papers.arxiv_2609_06531.restrictedSignalUncertaintyAt_iff_restrictedSetUncertaintyAt`,
  `restrictedSignalUncertaintyConjecture_iff_restrictedSetUncertaintyConjecture`.
* `\label{q:exponent}`:
  `Papers.arxiv_2609_06531.sharpGowersExponent`,
  `Papers.arxiv_2609_06531.nonempty_gowersUncertaintyExponents`,
  `Papers.arxiv_2609_06531.bddAbove_gowersUncertaintyExponents`,
  `Papers.arxiv_2609_06531.isGreatest_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.hasGowersUncertaintyExponent_iff_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.zero_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.one_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_pos`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_mono`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_le_two_pow_div_succ`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_one`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_two`,
  `Papers.arxiv_2609_06531.four_div_three_le_sharpGowersExponent`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_eq_two_pow_div_succ_iff`,
  `Papers.arxiv_2609_06531.sharpGowersExponent_lt_two_pow_div_succ_iff`.
* `\label{rem:selfdual}`:
  `Papers.arxiv_2609_06531.cubeSignedEquiv`, `Papers.arxiv_2609_06531.cubeSubgroupOrtho`,
  `Papers.arxiv_2609_06531.mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem`,
  `Papers.arxiv_2609_06531.map_cubeSignedEquiv_dualCubeSubgroup`,
  `Papers.arxiv_2609_06531.card_cubeSubgroupOrtho`,
  `Papers.arxiv_2609_06531.exists_gowersNorm_two_prodDFT_pow_four_div_ne`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_dual`,
  `Papers.arxiv_2609_06531.gowersUncertaintyConjectureAt_three_iff_prodDFT_indicator`, together with
  `ZMod.gowersNorm_pow_two_pow_eq_sum_dualCubeSubgroup`, `ZMod.gowersNorm_two_prodDFT_pow_four`,
  `ZMod.cubeSubgroup_eq_dualCubeSubgroup_iff`, `ZMod.gowersNorm_three_prodDFT_pow_eight`,
  `ZMod.gowersNorm_three_prodDFT`, and `ZMod.exists_gowersNorm_prodDFT_ne`.
-/

@[expose] public section

open Finset ZMod
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2609_06531

/-! ### Minimum-Weight Combinatorial Equality Bridge and Coset Coincidence -/

section MinFourierWeightBridge
/-- Pointwise equivalence between signal-level Gowers uncertainty equality
$1 = |\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^k}^{2^k / (k + 1)}$ and
combinatorial cube-count equality
$(N^d / |\mathrm{supp}(f)|)^{k + 1} = T_k(\mathrm{supp}(\widehat{f}))$. -/
theorem one_eq_mul_gowersNorm_indicator_rpow_iff_cubeCount {N d : ℕ} [NeZero N]
    {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) (k : ℕ) :
    1 = (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
          (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
      (((N ^ d : ℕ) : ℝ) / (#(Function.supportFinset f) : ℝ)) ^ (k + 1) =
        ((Function.supportFinset (prodDFT f)).cubeCount k : ℝ) := by
  have hE_pos : (0 : ℝ) < (#(Function.supportFinset f) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Function.supportFinset_nonempty_iff.mpr hf))
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.gowersNorm_indicator_one_rpow_div k (Function.supportFinset (prodDFT f)),
    Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_div_assoc', eq_comm,
    div_eq_one_iff_eq hNd_pos.ne', mul_comm (#(Function.supportFinset f) : ℝ),
    ← eq_div_iff hE_pos.ne', eq_comm]
  let a : ℝ := ((N ^ d : ℕ) : ℝ) / (#(Function.supportFinset f) : ℝ)
  let b : ℝ := ((Function.supportFinset (prodDFT f)).cubeCount k : ℝ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := congr_arg (fun r : ℝ ↦ r ^ (k + 1)) h
    rwa [← Real.rpow_natCast (b ^ ((1 : ℝ) / ((k : ℝ) + 1))) (k + 1),
      ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel hk1_ne, Real.rpow_one] at hp
  · have hrt := congr_arg (fun r : ℝ ↦ r ^ ((1 : ℝ) / ((k : ℝ) + 1))) h
    rwa [← Real.rpow_natCast a (k + 1), ← Real.rpow_mul (by positivity : 0 ≤ a),
      Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one] at hrt
/-- On every additive coset $S \subseteq (\mathbb{Z}/N\mathbb{Z})^d$, both the largest coset size
$c(S)$ and the normalized minimum Fourier weight ratio $N^d / m(S)$ coincide with $|S|$, and the
minimum-weight cube-count inequality holds with equality $(N^d / m(S))^{k+1} = T_k(S)$ for all
$k \in \mathbb{N}$. -/
theorem coset_minFourierWeight_maxCosetCard_cubeCount_eq {N d : ℕ} [NeZero N]
    {S : Finset (Fin d → ZMod N)} (hS : S.IsAddCoset) (k : ℕ) :
    (S.maxCosetCard : ℝ) = (#S : ℝ) ∧
    ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) = (#S : ℝ) ∧
    (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) = (S.cubeCount k : ℝ) :=
  ⟨by exact_mod_cast hS.maxCosetCard_eq,
   div_minFourierWeight_eq_card_of_isAddCoset hS,
   hS.minFourierWeight_pow_eq_cubeCount k⟩
end MinFourierWeightBridge

/-! ### Literal Signal-Level Reading of the Restricted Conjecture and Counterexample -/

section LiteralRestrictedConjecture
/-- Literal signal-level reading at fixed order $k$ asserting that every nonzero signal
$f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$ ($N \ge 2$, $d \ge 1$) satisfies
$1 \le |\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^k}^{2^k / (k + 1)}$ with
equality if and only if $\mathrm{supp}(\widehat{f})$ is an additive coset. -/
def LiteralRestrictedSignalConjectureAt (k : ℕ) : Prop :=
  ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
    ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
      (1 ≤ (#(Function.supportFinset f) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1))) ∧
      (1 = (#(Function.supportFinset f) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
        (Function.supportFinset (ZMod.prodDFT f)).IsAddCoset)
/-- Definitional unfolding of `ZMod.LiteralRestrictedSignalConjectureAt`. -/
lemma literalRestrictedSignalConjectureAt_def (k : ℕ) :
    LiteralRestrictedSignalConjectureAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          (1 ≤ (#(Function.supportFinset f) : ℝ) *
            AddCommGroup.gowersNorm k
              ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1))) ∧
          (1 = (#(Function.supportFinset f) : ℝ) *
            AddCommGroup.gowersNorm k
              ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
            (Function.supportFinset (ZMod.prodDFT f)).IsAddCoset) := Iff.rfl
/-- Literal signal-level reading of the restricted Gowers uncertainty conjecture across
$2 \le k \le 5$. -/
def LiteralRestrictedSignalConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → LiteralRestrictedSignalConjectureAt k
/-- Definitional unfolding of `Papers.arxiv_2609_06531.LiteralRestrictedSignalConjecture`. -/
lemma literalRestrictedSignalConjecture_def :
    LiteralRestrictedSignalConjecture ↔
      ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → LiteralRestrictedSignalConjectureAt k := Iff.rfl
/-- Non-extremal full-support signal $f = 2\delta_0 + \delta_1 + \delta_2$ on
`Fin 1 → ZMod 3`, whose physical support and Fourier support both equal the full group coset
`Finset.univ` while failing signal-level uncertainty equality. -/
def cosetFourierNonExtremalSignal (x : Fin 1 → ZMod 3) : ℂ :=
  if x 0 = 0 then 2 else 1
/-- Definitional unfolding of `ZMod.cosetFourierNonExtremalSignal`. -/
lemma cosetFourierNonExtremalSignal_def :
    cosetFourierNonExtremalSignal = fun x : Fin 1 → ZMod 3 ↦ if x 0 = 0 then 2 else 1 := rfl
@[simp, grind =] lemma cosetFourierNonExtremalSignal_apply (x : Fin 1 → ZMod 3) :
    cosetFourierNonExtremalSignal x = if x 0 = 0 then 2 else 1 := rfl
/-- The witness `ZMod.cosetFourierNonExtremalSignal` is nonzero. -/
theorem cosetFourierNonExtremalSignal_ne_zero : cosetFourierNonExtremalSignal ≠ 0 := by
  intro h; have h0 := congr_fun h 0; norm_num at h0
/-- The physical support of `ZMod.cosetFourierNonExtremalSignal` is the entire group
`Finset.univ`. -/
@[simp] theorem supportFinset_cosetFourierNonExtremalSignal :
    Function.supportFinset cosetFourierNonExtremalSignal = Finset.univ := by
  ext x; rw [Function.mem_supportFinset_iff, cosetFourierNonExtremalSignal_apply]
  simp only [Finset.mem_univ, iff_true]; split_ifs <;> norm_num
/-- The physical support of `ZMod.cosetFourierNonExtremalSignal` has cardinality $3$. -/
theorem card_supportFinset_cosetFourierNonExtremalSignal :
    #(Function.supportFinset cosetFourierNonExtremalSignal) = 3 := by
  rw [supportFinset_cosetFourierNonExtremalSignal, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_one]
/-- Explicit unitary DFT of `ZMod.cosetFourierNonExtremalSignal`:
$\widehat{f}(m) = 3^{-1/2} (3 \cdot \mathbf{1}_{m = 0} + 1)$. -/
theorem prodDFT_cosetFourierNonExtremalSignal (m : Fin 1 → ZMod 3) :
    prodDFT cosetFourierNonExtremalSignal m =
      ((((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((if m = 0 then (3 : ℂ) else 0) + 1) := by
  rw [prodDFT_apply]; congr 1
  have hdecomp (x : Fin 1 → ZMod 3) :
      cosetFourierNonExtremalSignal x * ZMod.stdAddChar (-dotProduct m x) =
        ZMod.stdAddChar (dotProduct (-m) x) +
          (if x = 0 then ZMod.stdAddChar (-dotProduct m x) else 0) := by
    have hx0 : x 0 = 0 ↔ x = 0 :=
      ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]; rfl, fun h ↦ by simp [h]⟩
    rw [cosetFourierNonExtremalSignal_apply, neg_dotProduct]
    by_cases hx : x = 0
    · rw [ite_eq_left (hx0.mpr hx), ite_eq_left hx]; ring
    · rw [ite_eq_right (mt hx0.mp hx), ite_eq_right hx]; ring
  simp_rw [hdecomp]
  simp only [Finset.sum_add_distrib, sum_stdAddChar_dotProduct (-m), neg_eq_zero, pow_one,
    Nat.cast_ofNat, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dotProduct_zero, neg_zero,
    AddChar.map_zero_eq_one]
/-- The Fourier support of `ZMod.cosetFourierNonExtremalSignal` is the entire frequency group
`Finset.univ`. -/
@[simp] theorem supportFinset_prodDFT_cosetFourierNonExtremalSignal :
    Function.supportFinset (prodDFT cosetFourierNonExtremalSignal) = Finset.univ := by
  ext m; rw [Function.mem_supportFinset_iff, prodDFT_cosetFourierNonExtremalSignal m]
  simp only [Finset.mem_univ, iff_true]
  have hscale : ((((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  refine mul_ne_zero hscale ?_; split_ifs <;> norm_num
/-- The Fourier support of `ZMod.cosetFourierNonExtremalSignal` has cardinality $3$. -/
theorem card_supportFinset_prodDFT_cosetFourierNonExtremalSignal :
    #(Function.supportFinset (prodDFT cosetFourierNonExtremalSignal)) = 3 := by
  rw [supportFinset_prodDFT_cosetFourierNonExtremalSignal, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, pow_one]
/-- The Fourier support of `ZMod.cosetFourierNonExtremalSignal` is an additive coset. -/
theorem isAddCoset_supportFinset_prodDFT_cosetFourierNonExtremalSignal :
    (Function.supportFinset (prodDFT cosetFourierNonExtremalSignal)).IsAddCoset := by
  rw [supportFinset_prodDFT_cosetFourierNonExtremalSignal]; exact Finset.isAddCoset_univ
/-- Despite both its physical support and Fourier support being additive cosets (`Finset.univ`),
`ZMod.cosetFourierNonExtremalSignal` is not a modulated coset indicator. -/
theorem not_isModulatedCosetIndicator_cosetFourierNonExtremalSignal :
    ¬ IsModulatedCosetIndicator cosetFourierNonExtremalSignal := by
  intro hmod
  have hprod := card_supportFinset_mul_prodDFT_of_isModulatedCosetIndicator hmod
  rw [card_supportFinset_cosetFourierNonExtremalSignal,
    card_supportFinset_prodDFT_cosetFourierNonExtremalSignal] at hprod
  norm_num at hprod
/-- For every order $k \in \mathbb{N}$, `ZMod.cosetFourierNonExtremalSignal` evaluates to
$|\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^k}^{2^k / (k + 1)} = 3$. -/
theorem mul_gowersNorm_indicator_prodDFT_cosetFourierNonExtremalSignal (k : ℕ) :
    (#(Function.supportFinset cosetFourierNonExtremalSignal) : ℝ) *
      AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT cosetFourierNonExtremalSignal) :
          Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = 3 := by
  rw [card_supportFinset_cosetFourierNonExtremalSignal,
    supportFinset_prodDFT_cosetFourierNonExtremalSignal, Finset.coe_univ, Set.indicator_univ,
    AddCommGroup.gowersNorm_one_const, Real.one_rpow, Nat.cast_ofNat, mul_one]
/-- The literal signal-level reading `ZMod.LiteralRestrictedSignalConjectureAt k` is false at
every order $k \in \mathbb{N}$ (including $k = 2$). -/
theorem not_literalRestrictedSignalConjectureAt (k : ℕ) :
    ¬ LiteralRestrictedSignalConjectureAt k := by
  intro h
  have heq := (h (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) cosetFourierNonExtremalSignal
    cosetFourierNonExtremalSignal_ne_zero).2.mpr
      isAddCoset_supportFinset_prodDFT_cosetFourierNonExtremalSignal
  rw [mul_gowersNorm_indicator_prodDFT_cosetFourierNonExtremalSignal k] at heq
  norm_num at heq
/-- The literal signal-level restricted conjecture across $2 \le k \le 5$ is false. -/
theorem not_literalRestrictedSignalConjecture : ¬ LiteralRestrictedSignalConjecture :=
  fun h ↦ not_literalRestrictedSignalConjectureAt 2 (h (by decide) (by decide))
end LiteralRestrictedConjecture

/-! ### Repaired Set-Level and Signal-Level Restricted Uncertainty Conjectures -/

section RepairedRestrictedConjectures
/-- Repaired set-level restricted Gowers uncertainty statement at order $k$: for every
$N \ge 2$, $d \ge 1$, and nonempty $S \subseteq (\mathbb{Z}/N\mathbb{Z})^d$,
$(N^d / m(S))^{k+1} \le T_k(S)$, with equality if and only if $S$ is an additive coset. -/
def RestrictedSetUncertaintyAt (k : ℕ) : Prop :=
  ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
    ∀ S : Finset (Fin d → ZMod N), S.Nonempty →
      ((((N ^ d : ℕ) : ℝ) / (ZMod.minFourierWeight S : ℝ)) ^ (k + 1) ≤
        (S.cubeCount k : ℝ)) ∧
      ((((N ^ d : ℕ) : ℝ) / (ZMod.minFourierWeight S : ℝ)) ^ (k + 1) =
        (S.cubeCount k : ℝ) ↔ S.IsAddCoset)
/-- Definitional unfolding of `ZMod.RestrictedSetUncertaintyAt`. -/
lemma restrictedSetUncertaintyAt_def (k : ℕ) :
    RestrictedSetUncertaintyAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ S : Finset (Fin d → ZMod N), S.Nonempty →
          ((((N ^ d : ℕ) : ℝ) / (ZMod.minFourierWeight S : ℝ)) ^ (k + 1) ≤
            (S.cubeCount k : ℝ)) ∧
          ((((N ^ d : ℕ) : ℝ) / (ZMod.minFourierWeight S : ℝ)) ^ (k + 1) =
            (S.cubeCount k : ℝ) ↔ S.IsAddCoset) := Iff.rfl
/-- Repaired set-level restricted Gowers uncertainty conjecture across $2 \le k \le 5$. -/
def RestrictedSetUncertaintyConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → RestrictedSetUncertaintyAt k
/-- Definitional unfolding of `Papers.arxiv_2609_06531.RestrictedSetUncertaintyConjecture`. -/
lemma restrictedSetUncertaintyConjecture_def :
    RestrictedSetUncertaintyConjecture ↔
      ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → RestrictedSetUncertaintyAt k := Iff.rfl
/-- At order $k = 2$, the set-level restricted uncertainty statement holds unconditionally. -/
theorem restrictedSetUncertaintyAt_two : RestrictedSetUncertaintyAt 2 := by
  rw [restrictedSetUncertaintyAt_def]; intro N _ hN d hd S hS
  exact ⟨(gowersUncertaintyConjectureAt_iff_minFourierWeight 2).mp
      gowersUncertaintyConjectureAt_two hN hd S hS,
    div_minFourierWeight_pow_three_eq_cubeCount_two_iff hS⟩
/-- Set-level restricted uncertainty at order $k$ implies `ZMod.GowersUncertaintyConjectureAt k`. -/
theorem RestrictedSetUncertaintyAt.gowersUncertaintyConjectureAt {k : ℕ}
    (h : RestrictedSetUncertaintyAt k) : GowersUncertaintyConjectureAt k :=
  (gowersUncertaintyConjectureAt_iff_minFourierWeight k).mpr fun _ _ hN _ hd S hS ↦
    (h hN hd S hS).1
/-- `ZMod.RestrictedSetUncertaintyConjecture` implies `ZMod.GowersUncertaintyConjectureAt k` for
every $2 \le k \le 5$. -/
theorem RestrictedSetUncertaintyConjecture.gowersUncertaintyConjectureAt {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (h : RestrictedSetUncertaintyConjecture) :
    GowersUncertaintyConjectureAt k :=
  (h hk2 hk5).gowersUncertaintyConjectureAt
/-- Repaired signal-level restricted Gowers uncertainty statement at order $k$: for every
$N \ge 2$, $d \ge 1$, and nonzero $f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$,
$1 \le |\mathrm{supp}(f)| \cdot \|1_{\mathrm{supp}(\widehat{f})}\|_{U^k}^{2^k / (k + 1)}$, with
equality if and only if $f$ is a nonzero modulated coset indicator. -/
def RestrictedSignalUncertaintyAt (k : ℕ) : Prop :=
  ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
    ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
      (1 ≤ (#(Function.supportFinset f) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1))) ∧
      (1 = (#(Function.supportFinset f) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
        ZMod.IsModulatedCosetIndicator f)
/-- Definitional unfolding of `ZMod.RestrictedSignalUncertaintyAt`. -/
lemma restrictedSignalUncertaintyAt_def (k : ℕ) :
    RestrictedSignalUncertaintyAt k ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          (1 ≤ (#(Function.supportFinset f) : ℝ) *
            AddCommGroup.gowersNorm k
              ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1))) ∧
          (1 = (#(Function.supportFinset f) : ℝ) *
            AddCommGroup.gowersNorm k
              ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
            ZMod.IsModulatedCosetIndicator f) := Iff.rfl
/-- Repaired signal-level restricted Gowers uncertainty conjecture across $2 \le k \le 5$. -/
def RestrictedSignalUncertaintyConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → RestrictedSignalUncertaintyAt k
/-- Definitional unfolding of `Papers.arxiv_2609_06531.RestrictedSignalUncertaintyConjecture`. -/
lemma restrictedSignalUncertaintyConjecture_def :
    RestrictedSignalUncertaintyConjecture ↔
      ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → RestrictedSignalUncertaintyAt k := Iff.rfl
/-- At order $k = 2$, the signal-level restricted uncertainty statement holds unconditionally. -/
theorem restrictedSignalUncertaintyAt_two : RestrictedSignalUncertaintyAt 2 := by
  rw [restrictedSignalUncertaintyAt_def]; intro N _ _ d _ f hf
  have hexp : (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
  rw [hexp]; exact ⟨gowers_u2_uncertainty hf, gowers_u2_uncertainty_eq_iff hf⟩
/-- Signal-level restricted uncertainty at order $k$ implies
`ZMod.GowersUncertaintyConjectureAt k`. -/
theorem RestrictedSignalUncertaintyAt.gowersUncertaintyConjectureAt {k : ℕ}
    (h : RestrictedSignalUncertaintyAt k) : GowersUncertaintyConjectureAt k := by
  rw [gowersUncertaintyConjectureAt_def, hasGowersUncertaintyExponent_def]
  exact fun _ _ hN _ hd f hf ↦ (h hN hd f hf).1
/-- `ZMod.RestrictedSignalUncertaintyConjecture` implies `ZMod.GowersUncertaintyConjectureAt k`
for every $2 \le k \le 5$. -/
theorem RestrictedSignalUncertaintyConjecture.gowersUncertaintyConjectureAt {k : ℕ}
    (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (h : RestrictedSignalUncertaintyConjecture) :
    GowersUncertaintyConjectureAt k :=
  (h hk2 hk5).gowersUncertaintyConjectureAt
/-- Signal-level restricted uncertainty at order $k$ implies set-level restricted uncertainty at
order $k$. -/
theorem RestrictedSignalUncertaintyAt.restrictedSetUncertaintyAt {k : ℕ}
    (h : RestrictedSignalUncertaintyAt k) : RestrictedSetUncertaintyAt k := by
  rw [restrictedSetUncertaintyAt_def]; intro N _ hN d hd S hS
  refine ⟨(gowersUncertaintyConjectureAt_iff_minFourierWeight k).mp
      h.gowersUncertaintyConjectureAt hN hd S hS,
    ⟨fun heq ↦ ?_, fun hcos ↦ hcos.minFourierWeight_pow_eq_cubeCount k⟩⟩
  obtain ⟨g, hg, hsub, hcard⟩ := exists_eq_minFourierWeight hS
  let Sg := Function.supportFinset (prodDFT g)
  have hlower : (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) ≤
      (Sg.cubeCount k : ℝ) := by
    rw [← hcard]
    exact (one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount hg k).mp (h hN hd g hg).1
  have hcube_eq : Sg.cubeCount k = S.cubeCount k :=
    le_antisymm (Finset.cubeCount_mono hsub) (by exact_mod_cast heq ▸ hlower)
  have hSg_eq : Sg = S := Finset.eq_of_subset_of_cubeCount_eq hsub hcube_eq
  have hg_eq : 1 = (#(Function.supportFinset g) : ℝ) * AddCommGroup.gowersNorm k
      ((Sg : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) :=
    (one_eq_mul_gowersNorm_indicator_rpow_iff_cubeCount hg k).mpr
      (by rw [hcard, show Function.supportFinset (prodDFT g) = S from hSg_eq, heq])
  exact hSg_eq ▸ isAddCoset_supportFinset_prodDFT_of_isModulatedCosetIndicator
    ((h hN hd g hg).2.mp hg_eq)
/-- Set-level restricted uncertainty at order $k$ conversely implies signal-level restricted
uncertainty at order $k$ via Matolcsi–Szűcs rigidity (`ZMod.donoho_stark_eq_iff`). -/
theorem RestrictedSetUncertaintyAt.restrictedSignalUncertaintyAt {k : ℕ}
    (h : RestrictedSetUncertaintyAt k) : RestrictedSignalUncertaintyAt k := by
  rw [restrictedSignalUncertaintyAt_def]; intro N _ hN d hd f hf
  refine ⟨h.gowersUncertaintyConjectureAt hN hd f hf,
    ⟨fun heq ↦ ?_, fun hmod ↦
      (mul_gowersNorm_indicator_prodDFT_rpow_of_isModulatedCosetIndicator hmod k).symm⟩⟩
  let E := Function.supportFinset f
  let S := Function.supportFinset (prodDFT f)
  have hS : S.Nonempty := Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf)
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have hm_pos : (0 : ℝ) < (minFourierWeight S : ℝ) := Nat.cast_pos.mpr (one_le_minFourierWeight hS)
  have hE_pos : (0 : ℝ) < (#E : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Function.supportFinset_nonempty_iff.mpr hf))
  have hm_le_E : (minFourierWeight S : ℝ) ≤ (#E : ℝ) := by
    exact_mod_cast minFourierWeight_le_card_supportFinset hf Finset.Subset.rfl
  have hdiv_le : ((N ^ d : ℕ) : ℝ) / (#E : ℝ) ≤ ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) :=
    div_le_div_of_nonneg_left hNd_pos.le hm_pos hm_le_E
  have hpow_le : (((N ^ d : ℕ) : ℝ) / (#E : ℝ)) ^ (k + 1) ≤
      (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) hdiv_le (k + 1)
  have hset := h hN hd S hS
  have hcube_eq : (((N ^ d : ℕ) : ℝ) / (#E : ℝ)) ^ (k + 1) = (S.cubeCount k : ℝ) :=
    (one_eq_mul_gowersNorm_indicator_rpow_iff_cubeCount hf k).mp heq
  have hset_eq : (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) =
      (S.cubeCount k : ℝ) := le_antisymm hset.1 (hcube_eq ▸ hpow_le)
  have hcos : S.IsAddCoset := hset.2.mp hset_eq
  have hpow_eq : (((N ^ d : ℕ) : ℝ) / (#E : ℝ)) ^ (k + 1) =
      (((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ)) ^ (k + 1) := hcube_eq.trans hset_eq.symm
  have hdiv_eq : ((N ^ d : ℕ) : ℝ) / (#E : ℝ) = ((N ^ d : ℕ) : ℝ) / (minFourierWeight S : ℝ) :=
    (pow_left_inj₀ (by positivity) (by positivity) (Nat.succ_ne_zero k)).mp hpow_eq
  have hE_eq_m : #E = minFourierWeight S := by
    have hmul : (#E : ℝ) = (minFourierWeight S : ℝ) := by
      have h1 := congr_arg (fun r : ℝ ↦ r * (#E : ℝ) * (minFourierWeight S : ℝ)) hdiv_eq
      rw [div_mul_cancel₀ _ hE_pos.ne', mul_right_comm, div_mul_cancel₀ _ hm_pos.ne'] at h1
      exact mul_left_cancel₀ hNd_pos.ne' h1.symm
    exact_mod_cast hmul
  exact (donoho_stark_eq_iff hf).mp (by
    rw [show #(Function.supportFinset f) = #E from rfl, hE_eq_m,
      minFourierWeight_mul_card_of_isAddCoset hcos])
/-- Equivalence between the signal-level and set-level repaired restricted uncertainty statements
at any order $k \in \mathbb{N}$. -/
theorem restrictedSignalUncertaintyAt_iff_restrictedSetUncertaintyAt (k : ℕ) :
    RestrictedSignalUncertaintyAt k ↔ RestrictedSetUncertaintyAt k :=
  ⟨RestrictedSignalUncertaintyAt.restrictedSetUncertaintyAt,
   RestrictedSetUncertaintyAt.restrictedSignalUncertaintyAt⟩
/-- `ZMod.RestrictedSignalUncertaintyConjecture` implies
`ZMod.RestrictedSetUncertaintyConjecture`. -/
theorem RestrictedSignalUncertaintyConjecture.restrictedSetUncertaintyConjecture
    (h : RestrictedSignalUncertaintyConjecture) : RestrictedSetUncertaintyConjecture :=
  fun _ hk2 hk5 ↦ (h hk2 hk5).restrictedSetUncertaintyAt
/-- `ZMod.RestrictedSetUncertaintyConjecture` implies
`ZMod.RestrictedSignalUncertaintyConjecture`. -/
theorem RestrictedSetUncertaintyConjecture.restrictedSignalUncertaintyConjecture
    (h : RestrictedSetUncertaintyConjecture) : RestrictedSignalUncertaintyConjecture :=
  fun _ hk2 hk5 ↦ (h hk2 hk5).restrictedSignalUncertaintyAt
/-- Equivalence between the signal-level and set-level repaired restricted Gowers uncertainty
conjectures across $2 \le k \le 5$. -/
theorem restrictedSignalUncertaintyConjecture_iff_restrictedSetUncertaintyConjecture :
    RestrictedSignalUncertaintyConjecture ↔ RestrictedSetUncertaintyConjecture :=
  ⟨RestrictedSignalUncertaintyConjecture.restrictedSetUncertaintyConjecture,
   RestrictedSetUncertaintyConjecture.restrictedSignalUncertaintyConjecture⟩
end RepairedRestrictedConjectures

/-! ### Sharp Gowers Uncertainty Exponent Sequence $(e_k)$ -/

section SharpGowersExponent
private lemma gowersNorm_indicator_support_prodDFT_pos {N d k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {f : (Fin d → ZMod N) → ℂ} (hf : f ≠ 0) :
    0 < AddCommGroup.gowersNorm k
      ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
        (1 : (Fin d → ZMod N) → ℂ)) := by
  let S := Function.supportFinset (prodDFT f)
  let g : (Fin d → ZMod N) → ℂ := (S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)
  have hpow : 0 < (AddCommGroup.gowersNorm k g) ^ (2 ^ k) := by
    rw [Finset.gowersNorm_indicator_one_pow_two_pow hk S]
    exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity)
      ((pow_pos (Finset.one_le_maxCosetCard_iff.mpr
        (Function.supportFinset_nonempty_iff.mpr (prodDFT_ne_zero_iff.mpr hf))) (k + 1)).trans_le
        (Finset.maxCosetCard_pow_le_cubeCount S k))))
      (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1))
  exact lt_of_le_of_ne (AddCommGroup.gowersNorm_nonneg hk g) fun h0 ↦ by
    rw [← h0, zero_pow (pow_ne_zero k two_ne_zero)] at hpow; exact lt_irrefl 0 hpow
private lemma gowersNorm_one_indicator {N d : ℕ} [NeZero N] (S : Finset (Fin d → ZMod N)) :
    AddCommGroup.gowersNorm 1
      ((S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)) =
      (#S : ℝ) / ((N ^ d : ℕ) : ℝ) := by
  classical
  rw [AddCommGroup.gowersNorm_one_eq_norm_expect, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsum : (∑ x : Fin d → ZMod N,
      (S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ) x) = (#S : ℂ) := by
    simp_rw [Set.indicator_apply, Finset.mem_coe, Pi.one_apply, Finset.sum_boole,
      Finset.filter_univ_mem]
  rw [hsum, norm_div, Complex.norm_natCast, Complex.norm_natCast]
private lemma hasGowersUncertaintyExponent_one {k : ℕ} (hk : 1 ≤ k) :
    HasGowersUncertaintyExponent k 1 := by
  rw [hasGowersUncertaintyExponent_def]; intro N _ _ d _ f hf
  let S := Function.supportFinset (prodDFT f)
  let g : (Fin d → ZMod N) → ℂ := (S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ)
  have hNd_pos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos N) d)
  have hu1 : (#S : ℝ) / ((N ^ d : ℕ) : ℝ) ≤ AddCommGroup.gowersNorm k g :=
    (gowersNorm_one_indicator S).symm.trans_le (AddCommGroup.gowersNorm_one_le hk g)
  rw [Real.rpow_one]
  calc
    (1 : ℝ) ≤ ((#(Function.supportFinset f) : ℝ) * (#S : ℝ)) / ((N ^ d : ℕ) : ℝ) := by
      rw [one_le_div hNd_pos]; exact_mod_cast donoho_stark_uncertainty hf
    _ = (#(Function.supportFinset f) : ℝ) * ((#S : ℝ) / ((N ^ d : ℕ) : ℝ)) := mul_div_assoc _ _ _
    _ ≤ (#(Function.supportFinset f) : ℝ) * AddCommGroup.gowersNorm k g :=
      mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
/-- Sharp Gowers $U^k$ uncertainty exponent
$e_k = \sup \{e \in \mathbb{R} \mid \mathrm{HasGowersUncertaintyExponent}\, k\, e\}$. -/
noncomputable def sharpGowersExponent (k : ℕ) : ℝ :=
  sSup {e : ℝ | HasGowersUncertaintyExponent k e}
/-- Definitional unfolding of `ZMod.sharpGowersExponent`. -/
lemma sharpGowersExponent_def (k : ℕ) :
    sharpGowersExponent k = sSup {e : ℝ | HasGowersUncertaintyExponent k e} := rfl
/-- The set of admissible Gowers uncertainty exponents at order $k$ is nonempty (containing $0$). -/
theorem nonempty_gowersUncertaintyExponents (k : ℕ) :
    {e : ℝ | HasGowersUncertaintyExponent k e}.Nonempty :=
  ⟨0, hasGowersUncertaintyExponent_zero k⟩
/-- For every $k \ge 1$, the set of admissible Gowers uncertainty exponents is bounded above by
$2^k / (k + 1)$. -/
theorem bddAbove_gowersUncertaintyExponents {k : ℕ} (hk : 1 ≤ k) :
    BddAbove {e : ℝ | HasGowersUncertaintyExponent k e} :=
  ⟨(2 : ℝ) ^ k / ((k : ℝ) + 1), fun _ he ↦
    le_two_pow_div_succ_of_hasGowersUncertaintyExponent hk he⟩
/-- For every $k \ge 1$, `ZMod.sharpGowersExponent k` is the greatest admissible Gowers $U^k$
uncertainty exponent. -/
theorem isGreatest_sharpGowersExponent {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {e : ℝ | HasGowersUncertaintyExponent k e} (sharpGowersExponent k) := by
  refine ⟨?_, fun e he ↦ le_csSup (bddAbove_gowersUncertaintyExponents hk) he⟩
  rw [Set.mem_ofPred_eq, hasGowersUncertaintyExponent_def]
  intro N _ hN d hd f hf
  let E := Function.supportFinset f
  let u : ℝ := AddCommGroup.gowersNorm k
    ((Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
      (1 : (Fin d → ZMod N) → ℂ))
  have hu_pos : 0 < u := gowersNorm_indicator_support_prodDFT_pos hk hf
  let C : Set ℝ := {e : ℝ | 1 ≤ (#E : ℝ) * u ^ e}
  have hu_cont : Continuous (fun e : ℝ ↦ u ^ e) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).congr
      fun e ↦ (Real.rpow_def_of_pos hu_pos e).symm
  have hclosed : IsClosed C :=
    isClosed_Ici.preimage (continuous_const.mul hu_cont)
  have hsub : {e : ℝ | HasGowersUncertaintyExponent k e} ⊆ C :=
    fun e he ↦ (hasGowersUncertaintyExponent_def k e).mp he hN hd f hf
  change sharpGowersExponent k ∈ C
  rw [← hclosed.closure_eq, sharpGowersExponent_def]
  exact closure_mono hsub (csSup_mem_closure (nonempty_gowersUncertaintyExponents k)
    (bddAbove_gowersUncertaintyExponents hk))
/-- Admissibility of an exponent $e \in \mathbb{R}$ at order $k \ge 1$ is equivalent to
$e \le \mathrm{sharpGowersExponent}\, k$. -/
theorem hasGowersUncertaintyExponent_iff_le_sharpGowersExponent {k : ℕ} (hk : 1 ≤ k) {e : ℝ} :
    HasGowersUncertaintyExponent k e ↔ e ≤ sharpGowersExponent k :=
  ⟨fun he ↦ (isGreatest_sharpGowersExponent hk).2 he,
   fun hle ↦ (isGreatest_sharpGowersExponent hk).1.anti hk hle⟩
/-- Nonnegativity $0 \le e_k$ for every $k \ge 1$. -/
theorem zero_le_sharpGowersExponent {k : ℕ} (hk : 1 ≤ k) : 0 ≤ sharpGowersExponent k :=
  (hasGowersUncertaintyExponent_iff_le_sharpGowersExponent hk).mp
    (hasGowersUncertaintyExponent_zero k)
/-- Donoho–Stark lower bound $1 \le e_k$ on the sharp Gowers uncertainty exponent for every
$k \ge 1$. -/
theorem one_le_sharpGowersExponent {k : ℕ} (hk : 1 ≤ k) : 1 ≤ sharpGowersExponent k :=
  (hasGowersUncertaintyExponent_iff_le_sharpGowersExponent hk).mp
    (hasGowersUncertaintyExponent_one hk)
/-- Strict positivity $0 < e_k$ for every $k \ge 1$. -/
theorem sharpGowersExponent_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sharpGowersExponent k :=
  zero_lt_one.trans_le (one_le_sharpGowersExponent hk)
/-- Monotonicity of the sharp Gowers uncertainty exponent sequence:
$e_{k_1} \le e_{k_2}$ whenever $1 \le k_1 \le k_2$. -/
theorem sharpGowersExponent_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    sharpGowersExponent k₁ ≤ sharpGowersExponent k₂ := by
  refine (hasGowersUncertaintyExponent_iff_le_sharpGowersExponent (hk₁.trans hle)).mp ?_
  rw [hasGowersUncertaintyExponent_def]; intro N _ hN d hd f hf
  let g : (Fin d → ZMod N) → ℂ :=
    (Function.supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
      (1 : (Fin d → ZMod N) → ℂ)
  have he₁ := (hasGowersUncertaintyExponent_def k₁ (sharpGowersExponent k₁)).mp
    (isGreatest_sharpGowersExponent hk₁).1 hN hd f hf
  exact he₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (AddCommGroup.gowersNorm_nonneg hk₁ g)
      (AddCommGroup.gowersNorm_mono hk₁ hle g) (zero_le_sharpGowersExponent hk₁))
    (Nat.cast_nonneg _))
/-- Coset upper bound $e_k \le 2^k / (k + 1)$ on the sharp Gowers uncertainty exponent for every
$k \ge 1$. -/
theorem sharpGowersExponent_le_two_pow_div_succ {k : ℕ} (hk : 1 ≤ k) :
    sharpGowersExponent k ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) :=
  le_two_pow_div_succ_of_hasGowersUncertaintyExponent hk (isGreatest_sharpGowersExponent hk).1
/-- Exact value $e_1 = 1$ at order $k = 1$ (Donoho–Stark exponent). -/
@[simp] theorem sharpGowersExponent_one : sharpGowersExponent 1 = 1 :=
  le_antisymm
    ((sharpGowersExponent_le_two_pow_div_succ (le_refl 1)).trans_eq (by norm_num))
    (one_le_sharpGowersExponent (le_refl 1))
/-- Exact value $e_2 = 4 / 3$ at order $k = 2$ (additive energy uncertainty exponent). -/
@[simp] theorem sharpGowersExponent_two : sharpGowersExponent 2 = 4 / 3 := by
  refine le_antisymm
    ((sharpGowersExponent_le_two_pow_div_succ (by decide : 1 ≤ 2)).trans_eq (by norm_num)) ?_
  refine (hasGowersUncertaintyExponent_iff_le_sharpGowersExponent (by decide : 1 ≤ 2)).mp ?_
  have h := (gowersUncertaintyConjectureAt_def 2).mp gowersUncertaintyConjectureAt_two
  rwa [show (2 : ℝ) ^ 2 / (((2 : ℕ) : ℝ) + 1) = 4 / 3 by norm_num] at h
/-- Lower bound $4 / 3 \le e_k$ for every order $k \ge 2$. -/
theorem four_div_three_le_sharpGowersExponent {k : ℕ} (hk : 2 ≤ k) :
    4 / 3 ≤ sharpGowersExponent k :=
  sharpGowersExponent_two ▸ sharpGowersExponent_mono (by decide : 1 ≤ 2) hk
/-- Equality $e_k = 2^k / (k + 1)$ holds at order $k \ge 1$ if and only if
`ZMod.GowersUncertaintyConjectureAt k` holds. -/
theorem sharpGowersExponent_eq_two_pow_div_succ_iff {k : ℕ} (hk : 1 ≤ k) :
    sharpGowersExponent k = (2 : ℝ) ^ k / ((k : ℝ) + 1) ↔ GowersUncertaintyConjectureAt k := by
  refine ⟨fun heq ↦ ?_, fun hconj ↦ ?_⟩
  · rw [gowersUncertaintyConjectureAt_def, ← heq]
    exact (isGreatest_sharpGowersExponent hk).1
  · exact le_antisymm (sharpGowersExponent_le_two_pow_div_succ hk)
      ((hasGowersUncertaintyExponent_iff_le_sharpGowersExponent hk).mp
        ((gowersUncertaintyConjectureAt_def k).mp hconj))
/-- Strict inequality $e_k < 2^k / (k + 1)$ holds at order $k \ge 1$ if and only if
`ZMod.GowersUncertaintyConjectureAt k` fails. -/
theorem sharpGowersExponent_lt_two_pow_div_succ_iff {k : ℕ} (hk : 1 ≤ k) :
    sharpGowersExponent k < (2 : ℝ) ^ k / ((k : ℝ) + 1) ↔ ¬ GowersUncertaintyConjectureAt k := by
  rw [← sharpGowersExponent_eq_two_pow_div_succ_iff hk, lt_iff_le_and_ne,
    and_iff_right (sharpGowersExponent_le_two_pow_div_succ hk)]
end SharpGowersExponent

/-! ### Hypercube Annihilator Isomorphism, $U^2$ Non-Constancy, and $k = 3$ Self-Duality -/

section SelfDualReformulation
/-- Signed hypercube parity automorphism $(\xi_\omega)_\omega \mapsto ((-1)^{|\omega|} \xi_\omega)$
on `(Fin k → Bool) → Fin d → ZMod N`. -/
def cubeSignedEquiv (N d k : ℕ) :
    ((Fin k → Bool) → Fin d → ZMod N) ≃+ ((Fin k → Bool) → Fin d → ZMod N) where
  toFun ξ ω := (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω
  invFun η ω := (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • η ω
  left_inv ξ := funext fun ω ↦ by
    simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  right_inv η := funext fun ω ↦ by
    simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  map_add' ξ₁ ξ₂ := funext fun ω ↦ by simp [smul_add]
@[simp, grind =] lemma cubeSignedEquiv_apply (N d k : ℕ)
    (ξ : (Fin k → Bool) → Fin d → ZMod N) (ω : Fin k → Bool) :
    cubeSignedEquiv N d k ξ ω = (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • ξ ω := rfl
@[simp, grind =] lemma cubeSignedEquiv_symm_apply (N d k : ℕ)
    (η : (Fin k → Bool) → Fin d → ZMod N) (ω : Fin k → Bool) :
    (cubeSignedEquiv N d k).symm η ω = (-1 : ℤ) ^ AddCommGroup.cubeWeight ω • η ω := rfl
/-- Annihilator subgroup $H_k^\perp \le ((\mathbb{Z}/N\mathbb{Z})^d)^{\{0,1\}^k}$ of the primal
cube subgroup `ZMod.cubeSubgroup N d k` under the vertexwise dot-product pairing
$\langle \eta, y \rangle = \sum_{\omega \in \{0,1\}^k} \eta_\omega \cdot y_\omega$. -/
def cubeSubgroupOrtho (N d k : ℕ) : AddSubgroup ((Fin k → Bool) → Fin d → ZMod N) where
  carrier := {η | ∀ y ∈ cubeSubgroup N d k, ∑ ω : Fin k → Bool, dotProduct (η ω) (y ω) = 0}
  zero_mem' _ _ := Finset.sum_eq_zero fun _ _ ↦ zero_dotProduct _
  add_mem' ha hb y hy := by
    simp_rw [Pi.add_apply, add_dotProduct]
    rw [Finset.sum_add_distrib, ha y hy, hb y hy, add_zero]
  neg_mem' ha y hy := by
    simp_rw [Pi.neg_apply, neg_dotProduct]
    rw [Finset.sum_neg_distrib, ha y hy, neg_zero]
/-- Definitional carrier formula for `ZMod.cubeSubgroupOrtho`. -/
lemma cubeSubgroupOrtho_def (N d k : ℕ) :
    (cubeSubgroupOrtho N d k : Set ((Fin k → Bool) → Fin d → ZMod N)) =
      {η | ∀ y ∈ cubeSubgroup N d k, ∑ ω : Fin k → Bool, dotProduct (η ω) (y ω) = 0} := rfl
@[simp, grind =] lemma mem_cubeSubgroupOrtho_iff {N d k : ℕ}
    {η : (Fin k → Bool) → Fin d → ZMod N} :
    η ∈ cubeSubgroupOrtho N d k ↔
      ∀ y ∈ cubeSubgroup N d k, ∑ ω : Fin k → Bool, dotProduct (η ω) (y ω) = 0 := Iff.rfl
private lemma sum_dotProduct_cubeParam {N d k : ℕ}
    (η : (Fin k → Bool) → Fin d → ZMod N) (x : Fin d → ZMod N) (h : Fin k → Fin d → ZMod N) :
    (∑ ω : Fin k → Bool, dotProduct (η ω) (x + AddCommGroup.cubeShift ω h)) =
      dotProduct (∑ ω : Fin k → Bool, η ω) x +
        ∑ i : Fin k, dotProduct (∑ ω : Fin k → Bool with ω i = true, η ω) (h i) := by
  have hterm (ω : Fin k → Bool) :
      dotProduct (η ω) (x + AddCommGroup.cubeShift ω h) =
        dotProduct (η ω) x +
          ∑ i : Fin k, if ω i = true then dotProduct (η ω) (h i) else 0 := by
    rw [dotProduct_add, AddCommGroup.cubeShift_def, dotProduct_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← sum_dotProduct, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, ← sum_dotProduct]
/-- A tuple $\xi$ belongs to the dual phase subgroup $L_k$ if and only if its parity-signed image
$\eta_\omega = (-1)^{|\omega|} \xi_\omega$ lies in the annihilator $H_k^\perp$. -/
theorem mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem {N d k : ℕ}
    {ξ : (Fin k → Bool) → Fin d → ZMod N} :
    ξ ∈ dualCubeSubgroup N d k ↔ cubeSignedEquiv N d k ξ ∈ cubeSubgroupOrtho N d k := by
  rw [mem_dualCubeSubgroup_iff, mem_cubeSubgroupOrtho_iff]; constructor
  · rintro ⟨h0, hi⟩ _ ⟨⟨x, h⟩, rfl⟩
    change (∑ ω : Fin k → Bool,
      dotProduct (cubeSignedEquiv N d k ξ ω) (x + AddCommGroup.cubeShift ω h)) = 0
    rw [sum_dotProduct_cubeParam]; simp_rw [cubeSignedEquiv_apply]
    rw [h0, zero_dotProduct, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hi i, zero_dotProduct]
  · intro hortho
    have hparam (x : Fin d → ZMod N) (h : Fin k → Fin d → ZMod N) :
        dotProduct (∑ ω : Fin k → Bool, cubeSignedEquiv N d k ξ ω) x +
          ∑ i : Fin k,
            dotProduct (∑ ω : Fin k → Bool with ω i = true, cubeSignedEquiv N d k ξ ω) (h i) =
          0 := by
      rw [← sum_dotProduct_cubeParam]
      exact hortho (cubeParamHom N d k (x, h)) (mem_cubeSubgroup_iff.mpr ⟨(x, h), rfl⟩)
    refine ⟨funext fun j ↦ ?_, fun i₀ ↦ funext fun j ↦ ?_⟩
    · simpa [dotProduct_single] using hparam (Pi.single j 1) 0
    · have hj := hparam 0 (Pi.single i₀ (Pi.single j 1))
      rw [dotProduct_zero, zero_add, Fintype.sum_eq_single i₀
        (fun i hi ↦ by rw [Pi.single_eq_of_ne hi, dotProduct_zero])] at hj
      simpa [Pi.single_eq_same, dotProduct_single] using hj
/-- The signed hypercube automorphism carries $L_k$ isomorphically onto $H_k^\perp$. -/
theorem map_cubeSignedEquiv_dualCubeSubgroup (N d k : ℕ) :
    (dualCubeSubgroup N d k).map (cubeSignedEquiv N d k).toAddMonoidHom =
      cubeSubgroupOrtho N d k := by
  ext η; rw [AddSubgroup.mem_map]; constructor
  · rintro ⟨ξ, hξ, rfl⟩; exact mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem.mp hξ
  · intro hη
    refine ⟨(cubeSignedEquiv N d k).symm η, ?_, (cubeSignedEquiv N d k).apply_symm_apply η⟩
    rw [mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem, (cubeSignedEquiv N d k).apply_symm_apply]
    exact hη
/-- Order of the hypercube annihilator subgroup $H_k^\perp$ for $k \ge 1$:
$|H_k^\perp| = N^{d(2^k - (k + 1))}$. -/
theorem card_cubeSubgroupOrtho {N d k : ℕ} [NeZero N] (hk : 1 ≤ k) :
    Nat.card (cubeSubgroupOrtho N d k) = N ^ (d * (2 ^ k - (k + 1))) := by
  rw [← card_dualCubeSubgroup (N := N) (d := d) hk]
  refine Nat.card_congr
    { toFun := fun η ↦ ⟨(cubeSignedEquiv N d k).symm η.1, by
        rw [mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem,
          (cubeSignedEquiv N d k).apply_symm_apply]
        exact η.2⟩
      invFun := fun ξ ↦ ⟨cubeSignedEquiv N d k ξ.1,
        mem_dualCubeSubgroup_iff_cubeSignedEquiv_mem.mp ξ.2⟩
      left_inv := fun η ↦ Subtype.ext ((cubeSignedEquiv N d k).apply_symm_apply η.1)
      right_inv := fun ξ ↦ Subtype.ext ((cubeSignedEquiv N d k).symm_apply_apply ξ.1) }
/-- Whenever $N \ge 2$ and $d \ge 1$, the fourth-power $U^2$ ratio
$\|\widehat{f}\|_{U^2}^4 / \|f\|_{U^2}^4$ is not constant across nonzero signals
$f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$ (witnessed by $\mathbf{1}_{\{0\}}$ and $1$). -/
theorem exists_gowersNorm_two_prodDFT_pow_four_div_ne {N d : ℕ} [NeZero N]
    (hN : 2 ≤ N) (hd : 1 ≤ d) :
    ∃ f₁ f₂ : (Fin d → ZMod N) → ℂ, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      (AddCommGroup.gowersNorm 2 (prodDFT f₁)) ^ 4 / (AddCommGroup.gowersNorm 2 f₁) ^ 4 ≠
      (AddCommGroup.gowersNorm 2 (prodDFT f₂)) ^ 4 / (AddCommGroup.gowersNorm 2 f₂) ^ 4 := by
  let f₁ : (Fin d → ZMod N) → ℂ :=
    (({0} : Finset (Fin d → ZMod N)) : Set (Fin d → ZMod N)).indicator
      (1 : (Fin d → ZMod N) → ℂ)
  let f₂ : (Fin d → ZMod N) → ℂ := 1
  have hf₁ : f₁ ≠ 0 := fun h ↦ by simpa [f₁] using congr_fun h 0
  have hf₂ : f₂ ≠ 0 := fun h ↦ by simpa [f₂] using congr_fun h 0
  refine ⟨f₁, f₂, hf₁, hf₂, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hf₁_u2 : (AddCommGroup.gowersNorm 2 f₁) ^ 4 = 1 / ((N : ℝ) ^ d) ^ 3 := by
    have h := Finset.gowersNorm_indicator_one_pow_two_pow (by decide : 1 ≤ 2)
      ({0} : Finset (Fin d → ZMod N))
    simpa [f₁, show 2 ^ 2 = 4 by rfl, show 2 + 1 = 3 by rfl, Finset.cubeCount_singleton,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] using h
  have hf₁_dft : (AddCommGroup.gowersNorm 2 (prodDFT f₁)) ^ 4 = ((N : ℝ) ^ (2 * d))⁻¹ := by
    rw [gowersNorm_two_prodDFT_pow_four f₁]
    have hsum1 : (∑ x : Fin d → ZMod N, ‖f₁ x‖ ^ 4) = 1 := by
      rw [Fintype.sum_eq_single (0 : Fin d → ZMod N)]
      · simp [f₁]
      · intro x hx; simp [f₁, hx]
    rw [hsum1, mul_one]
  have hf₂_u2 : (AddCommGroup.gowersNorm 2 f₂) ^ 4 = 1 := by
    simp [f₂, AddCommGroup.gowersNorm_one_const]
  have hf₂_dft : (AddCommGroup.gowersNorm 2 (prodDFT f₂)) ^ 4 =
      ((N : ℝ) ^ (2 * d))⁻¹ * (N : ℝ) ^ d := by
    rw [gowersNorm_two_prodDFT_pow_four f₂]; simp [f₂, ZMod.card, Fintype.card_fin]
  have hrat₁ : (AddCommGroup.gowersNorm 2 (prodDFT f₁)) ^ 4 /
      (AddCommGroup.gowersNorm 2 f₁) ^ 4 = (N : ℝ) ^ d := by
    rw [hf₁_dft, hf₁_u2, show (N : ℝ) ^ (2 * d) = ((N : ℝ) ^ d) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [hN_ne]
  have hrat₂ : (AddCommGroup.gowersNorm 2 (prodDFT f₂)) ^ 4 /
      (AddCommGroup.gowersNorm 2 f₂) ^ 4 = ((N : ℝ) ^ d)⁻¹ := by
    rw [hf₂_dft, hf₂_u2, div_one,
      show (N : ℝ) ^ (2 * d) = ((N : ℝ) ^ d) ^ 2 by rw [mul_comm, pow_mul]]
    field_simp [hN_ne]
  rw [hrat₁, hrat₂]
  have hNd_gt_one : (1 : ℝ) < (N : ℝ) ^ d := by
    have h2 : 2 ≤ N ^ d := (show 2 = 2 ^ 1 by rfl) ▸
      (Nat.pow_le_pow_left hN 1).trans (Nat.pow_le_pow_right (by omega) hd)
    have h2R : (2 : ℝ) ≤ (N : ℝ) ^ d := by exact_mod_cast h2
    linarith
  exact (lt_trans (inv_lt_one_of_one_lt₀ hNd_gt_one) hNd_gt_one).ne'
/-- **Fourier-dual reformulation of the $k = 3$ Gowers uncertainty conjecture**:
`ZMod.GowersUncertaintyConjectureAt 3` is equivalent to the dual inequality
$1 \le |\mathrm{supp}(\widehat{f})| \cdot \|1_{\mathrm{supp}(f)}\|_{U^3}^2$ for all nonzero
$f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$ ($N \ge 2$, $d \ge 1$). -/
theorem gowersUncertaintyConjectureAt_three_iff_dual :
    GowersUncertaintyConjectureAt 3 ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          1 ≤ (#(Function.supportFinset (ZMod.prodDFT f)) : ℝ) *
            AddCommGroup.gowersNorm 3
              ((Function.supportFinset f : Set (Fin d → ZMod N)).indicator
                (1 : (Fin d → ZMod N) → ℂ)) ^ (2 : ℝ) := by
  have hexp : (2 : ℝ) ^ 3 / (((3 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
  simpa only [hexp] using gowersUncertaintyConjectureAt_iff_prodDFT 3
/-- **$U^3$ Fourier self-dual indicator reformulation at $k = 3$**: because
$\|\widehat{g}\|_{U^3} = \|g\|_{U^3}$ with no $N$-dependent factor, the $k = 3$ conjecture is
equivalent to $1 \le |\mathrm{supp}(f)| \cdot \|\widehat{1_{\mathrm{supp}(\widehat{f})}}\|_{U^3}^2$
for all nonzero $f : (\mathbb{Z}/N\mathbb{Z})^d \to \mathbb{C}$ ($N \ge 2$, $d \ge 1$). -/
theorem gowersUncertaintyConjectureAt_three_iff_prodDFT_indicator :
    GowersUncertaintyConjectureAt 3 ↔
      ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
        ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
          1 ≤ (#(Function.supportFinset f) : ℝ) *
            AddCommGroup.gowersNorm 3
              (ZMod.prodDFT
                ((Function.supportFinset (ZMod.prodDFT f) : Set (Fin d → ZMod N)).indicator
                  (1 : (Fin d → ZMod N) → ℂ))) ^ (2 : ℝ) := by
  rw [gowersUncertaintyConjectureAt_def, hasGowersUncertaintyExponent_def]
  have hexp : (2 : ℝ) ^ 3 / (((3 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
  rw [hexp]
  exact forall₅_congr fun _ _ _ _ _ ↦
    forall₂_congr fun f _ ↦ by rw [gowersNorm_three_prodDFT]
end SelfDualReformulation

end Papers.arxiv_2609_06531
