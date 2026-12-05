module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11031.EndoTwistedConjAlgorithm

/-!
# Outer Fixed Points, Weakly Outer Fixed Points, and Endo-Twisted Conjugacy in $\mathrm{BS}(1, n)$

This module formalizes Section 4 of Mallika Roy, *"Endo-Twisted
Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"* (`arXiv:2602.11031`,
`main.tex`), establishing the connection between fixed points in the
conjugacy class $[a]$ (or weakly outer fixed points) of inner-twisted type-I endomorphisms and
right-twisted conjugacy in `BaumslagSolitar 1 n`:

- **Endomorphisms $\varphi_z$ and centralizer of $a$**: `phiOfZ` sending $a \mapsto a$ and
  $t \mapsto z$ whenever $z a z^{-1} = a^n$, its construction from `exponentHom 1 n z = ofAdd 1`
  (`conj_a_zpow_of_exponentHom_eq_one`), identification `phiOfZ_eq_typeIEnd` with
  `typeIEnd hn0 1 β'`, and `commute_a_iff_exists_bsPowA` characterizing elements commuting with
  `a 1 n` for `n ∉ {0, 1, -1}` as fractional powers `bsPowA hn0 α`.
- **Inner-twisted type-I endomorphisms `conjFixedPsiI`**: the endomorphism $a \mapsto u a u^{-1}$,
  $t \mapsto a^\beta t$ for arbitrary $u \in \mathrm{BS}(1, n)$ and $\beta \in \mathbb{Z}[1/n]$,
  together with `conjFixedPsiI_eq_typeIEnd` and conjugation factorization
  `conjFixedPsiI_eq_conj_phiOfZ`.
- **Theorem `\label{thm: TCP FP}` and its Corollary**: `tcp_fp_conj_rel`, `tcp_fp_iff`,
  `tcp_fp_params_iff`, and `tcp_fp_general_iff`, together with computability certificates
  `computablePred_tcp_fp_word`, `computablePred_tcp_fp_word_general`,
  `computablePred_inter_conj_a_fixedSubgroup`, and
  `computablePred_inter_conj_a_fixedSubgroup_powA`.
- **Construction `\label{con: main con}` and Observation `\label{obs: WFP}`**: existence and
  uniqueness `exists_beta'_conj_t_eq` for $u^{-1} a^\beta t u = a^{\beta'} t$, normal-form action
  `conjFixedPsiI_bsNormalForm`, and the complete characterization
  `isWeaklyFixedPoint_conjFixedPsiI_iff` of weakly fixed points of `conjFixedPsiI`.
- **Sharp repaired Proposition `\label{prop: TCP WFP}` and final Corollary**: `tcp_wfp_exponent_eq`,
  `tcp_wfp_centralizer_coset`, `tcp_wfp_repaired`, `tcp_wfop_cor_repaired`, and the non-vacuity /
  separation witness `outerFixedPoints_bs_two_witness` in `BaumslagSolitar 1 2`.

## Main declarations

- `Papers.arxiv_2602_11031.phiOfZ`, `Papers.arxiv_2602_11031.phiOfZ_def`,
  `Papers.arxiv_2602_11031.phiOfZ_a`, `Papers.arxiv_2602_11031.phiOfZ_t`,
  `Papers.arxiv_2602_11031.conj_a_zpow_of_exponentHom_eq_one`,
  `Papers.arxiv_2602_11031.phiOfZ_eq_typeIEnd`,
  `Papers.arxiv_2602_11031.commute_a_iff_exists_bsPowA`.
- `Papers.arxiv_2602_11031.conjFixedPsiI_rel`, `Papers.arxiv_2602_11031.conjFixedPsiI`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_def`, `Papers.arxiv_2602_11031.conjFixedPsiI_a`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_t`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_eq_typeIEnd`,
  `Papers.arxiv_2602_11031.exponentHom_conjFixedPsiI`.
- `Papers.arxiv_2602_11031.exponentHom_conj_bsNormalForm_one`,
  `Papers.arxiv_2602_11031.tcp_fp_conj_rel`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_eq_conj_phiOfZ`,
  `Papers.arxiv_2602_11031.tcp_fp_general_iff`, `Papers.arxiv_2602_11031.tcp_fp_iff`,
  `Papers.arxiv_2602_11031.tcp_fp_params_iff`.
- `Papers.arxiv_2602_11031.computablePred_tcp_fp_word_general`,
  `Papers.arxiv_2602_11031.computablePred_tcp_fp_word`,
  `Papers.arxiv_2602_11031.computablePred_inter_conj_a_fixedSubgroup`,
  `Papers.arxiv_2602_11031.computablePred_inter_conj_a_fixedSubgroup_powA`,
  `Papers.arxiv_2602_11031.inter_conj_a_fixedSubgroup_of_rightTwistedConj`.
- `Papers.arxiv_2602_11031.exists_beta'_conj_t_eq`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_bsNormalForm`,
  `Papers.arxiv_2602_11031.isWeaklyFixedPoint_conjFixedPsiI_iff`.
- `Papers.arxiv_2602_11031.tcp_wfp_exponent_eq`,
  `Papers.arxiv_2602_11031.tcp_wfp_centralizer_coset`,
  `Papers.arxiv_2602_11031.tcp_wfp_repaired`,
  `Papers.arxiv_2602_11031.tcp_wfop_cor_repaired`,
  `Papers.arxiv_2602_11031.outerFixedPoints_bs_two_witness`.

## Source correspondence

All labels below refer to `main.tex`:
- `\varphi_z` and centralizer of `a`: `Papers.arxiv_2602_11031.phiOfZ`,
  `Papers.arxiv_2602_11031.conj_a_zpow_of_exponentHom_eq_one`,
  `Papers.arxiv_2602_11031.phiOfZ_eq_typeIEnd`,
  `Papers.arxiv_2602_11031.commute_a_iff_exists_bsPowA`.
- Theorem `\label{thm: TCP FP}` (`\eqref{eq: TCP OP}`):
  `Papers.arxiv_2602_11031.tcp_fp_conj_rel`, `Papers.arxiv_2602_11031.tcp_fp_iff`,
  `Papers.arxiv_2602_11031.tcp_fp_params_iff`,
  `Papers.arxiv_2602_11031.tcp_fp_general_iff`.
- Corollary after `\label{thm: TCP FP}`:
  `Papers.arxiv_2602_11031.computablePred_tcp_fp_word_general`,
  `Papers.arxiv_2602_11031.computablePred_tcp_fp_word`,
  `Papers.arxiv_2602_11031.computablePred_inter_conj_a_fixedSubgroup`,
  `Papers.arxiv_2602_11031.computablePred_inter_conj_a_fixedSubgroup_powA`,
  `Papers.arxiv_2602_11031.inter_conj_a_fixedSubgroup_of_rightTwistedConj`.
- Construction `\label{con: main con}`: `Papers.arxiv_2602_11031.conjFixedPsiI`,
  `Papers.arxiv_2602_11031.exists_beta'_conj_t_eq`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_eq_conj_phiOfZ`,
  `Papers.arxiv_2602_11031.conjFixedPsiI_bsNormalForm`.
- Observation `\label{obs: WFP}`:
  `Papers.arxiv_2602_11031.isWeaklyFixedPoint_conjFixedPsiI_iff`.
- Repaired Proposition `\label{prop: TCP WFP}` and final Corollary:
  `Papers.arxiv_2602_11031.tcp_wfp_exponent_eq`,
  `Papers.arxiv_2602_11031.tcp_wfp_centralizer_coset`,
  `Papers.arxiv_2602_11031.tcp_wfp_repaired`,
  `Papers.arxiv_2602_11031.tcp_wfop_cor_repaired`.

## Formalization Notes

- In `\label{thm: TCP FP}`, the integer ordering constraint `0 \le r \le q` is not needed in
  `Localization.Away n` (`tcp_fp_iff` holds for arbitrary `\nu, \beta : Localization.Away n`).
  Furthermore, whenever `u = a^\nu` (`exponentHom 1 n u = 1`), `a 1 n` itself lies in
  `[a] \cap \mathrm{Fix}(\psi^I)` (corresponding to `w = 1, \alpha = -\nu`), while for arbitrary
  `u : BaumslagSolitar 1 n`, `[a] \cap \mathrm{Fix}(\psi^I)` is non-empty if and only if
  `exponentHom 1 n u = 1` (`tcp_fp_general_iff`).
- In the Corollary after `\label{thm: TCP FP}`, the source takes a single fixed
  `\alpha \in \mathbb{Z}[1/n]` as input and reduces `u^{-1} \sim_{\varphi_z} a^\alpha` to
  `\label{thm: main TCP}`; that fixed-`\alpha` twisted-conjugacy condition implies
  `[a] \cap \mathrm{Fix}(\psi^I) \neq \emptyset`, whereas the converse involves existential
  `\alpha`. Both the word-level `\varphi_z`-twisted conjugacy predicate
  (`computablePred_tcp_fp_word`) and non-emptiness of `[a] \cap \mathrm{Fix}(\psi^I)`
  (`computablePred_inter_conj_a_fixedSubgroup`) are computable.
- In `\label{prop: TCP WFP}` and its Corollary, the source writes `\psi^I` instead of
  `\widetilde{\psi}^I` in the display and `x` instead of `w` in the Corollary proof, assumes
  `g_2 = a^\gamma t^d` without justifying why `g_2` shares the `t`-exponent `d` of
  `a^\alpha t^d` (established in `tcp_wfp_exponent_eq`), and deduces from commutation of
  `h := (g_1 \varphi_x) u^{-1} g_1^{-1} (g')^{-1}` with `a^{\gamma + \mu \beta'} t^d` that
  `h = 1`. In fact, `h` only lies in `Subgroup.centralizer {a^{\gamma + \mu \beta'} t^d}` and can
  be non-identity for an arbitrary right conjugator `g'` (`outerFixedPoints_bs_two_witness`);
  shifting `g'` by `h` produces `g'' := h * g'` (depending on `g_1, w, u` in addition to
  `\widetilde{\psi}^I` and `a^\alpha t^d`) satisfying both
  `(g'')^{-1} a^{\gamma + \mu \beta'} t^d g'' = a^\alpha t^d` and
  `u^{-1} = (g_1 \varphi_x)^{-1} g'' g_1` (`tcp_wfp_centralizer_coset`, `tcp_wfp_repaired`,
  `tcp_wfop_cor_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

private lemma bsPowA_one_eq_a {n : ℤ} (hn0 : n ≠ 0) : bsPowA hn0 1 = a 1 n := by
  simpa only [Int.cast_one, zpow_one] using bsPowA_intCast hn0 1

/-! ### Endomorphisms $\varphi_z$ and the Centralizer of $a$ -/

section PhiOfZAndCentralizer

/-- Endomorphism $\varphi_z$ of `BaumslagSolitar 1 n` fixing `a 1 n` and sending `t 1 n` to `z`,
given the defining relation `z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n`. -/
noncomputable def phiOfZ (n : ℤ) (z : BaumslagSolitar 1 n)
    (hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n) :
    BaumslagSolitar 1 n →* BaumslagSolitar 1 n :=
  lift (a 1 n) z hz

/-- Unfolding equation for `Papers.arxiv_2602_11031.phiOfZ`. -/
theorem phiOfZ_def (n : ℤ) (z : BaumslagSolitar 1 n)
    (hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n) :
    phiOfZ n z hz = lift (a 1 n) z hz := rfl

/-- Evaluation of `Papers.arxiv_2602_11031.phiOfZ` on the base generator `a 1 n`. -/
@[simp, grind =] theorem phiOfZ_a (n : ℤ) (z : BaumslagSolitar 1 n)
    (hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n) :
    phiOfZ n z hz (a 1 n) = a 1 n := by
  rw [phiOfZ_def, lift_a]

/-- Evaluation of `Papers.arxiv_2602_11031.phiOfZ` on the conjugating generator `t 1 n`. -/
@[simp, grind =] theorem phiOfZ_t (n : ℤ) (z : BaumslagSolitar 1 n)
    (hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n) :
    phiOfZ n z hz (t 1 n) = z := by
  rw [phiOfZ_def, lift_t]

/-- Any element `z : BaumslagSolitar 1 n` (`n ≠ 0`) with
`exponentHom 1 n z = Multiplicative.ofAdd 1` satisfies the defining conjugation relation
`z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n`. -/
theorem conj_a_zpow_of_exponentHom_eq_one {n : ℤ} (hn0 : n ≠ 0) {z : BaumslagSolitar 1 n}
    (hz : exponentHom 1 n z = Multiplicative.ofAdd 1) :
    z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n := by
  obtain ⟨⟨β', c⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 z
  rw [← hnf, exponentHom_bsNormalForm] at hz
  have hc : c = 1 := Multiplicative.ofAdd.injective hz
  subst hc
  rw [← hnf, bsNormalForm_def, zpow_one, ← bsPowA_one_eq_a hn0]
  exact typeIEnd_rel hn0 1 β'

/-- Whenever `z = bsNormalForm hn0 β' 1`, `phiOfZ n z hz` coincides with the type-I endomorphism
`typeIEnd hn0 1 β'`. -/
theorem phiOfZ_eq_typeIEnd {n : ℤ} (hn0 : n ≠ 0) {z : BaumslagSolitar 1 n}
    (β' : Localization.Away n) (hz_eq : z = bsNormalForm hn0 β' 1)
    (hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n) :
    phiOfZ n z hz = typeIEnd hn0 1 β' := by
  refine hom_ext ?_ ?_
  · rw [phiOfZ_a, typeIEnd_a, bsPowA_one_eq_a hn0]
  · rw [phiOfZ_t, hz_eq, typeIEnd_t_eq_bsNormalForm]

/-- For `n ∉ {0, 1, -1}`, an element `g : BaumslagSolitar 1 n` commutes with `a 1 n` if and only if
`g = bsPowA hn0 α` for some `α : Localization.Away n`. -/
theorem commute_a_iff_exists_bsPowA {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (g : BaumslagSolitar 1 n) :
    g * a 1 n = a 1 n * g ↔ ∃ α : Localization.Away n, g = bsPowA hn0 α := by
  constructor
  · intro hcomm
    obtain ⟨⟨α, c⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 g
    have ha : a 1 n = bsNormalForm hn0 1 0 := by
      rw [bsNormalForm_def, zpow_zero, mul_one, bsPowA_one_eq_a hn0]
    rw [ha, bsNormalForm_mul, bsNormalForm_mul] at hcomm
    obtain ⟨hcoeff, -⟩ := (bsNormalForm_inj hn0).mp hcomm
    have hunit :
        (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) = 1 := by
      have h1 :
          (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) + α =
            1 + α := by
        calc
          (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) + α
              = α + (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) :
                  Localization.Away n)) * 1 := by ring
          _ = 1 + (((localizationScaleUnit n ^ (0 : ℤ) : (Localization.Away n)ˣ) :
                  Localization.Away n)) * α := hcoeff
          _ = 1 + α := by simp
      exact add_right_cancel h1
    have hrat := congrArg (localizationToRat hn0) hunit
    rw [localizationToRat_scaleUnit_zpow, map_one] at hrat
    have hc : c = 0 := by
      by_contra hc0
      exact zpow_rat_ne_one_of_ne hn0 hn1 hnm1 hc0 hrat
    subst hc
    exact ⟨α, by rw [bsNormalForm_def, zpow_zero, mul_one]⟩
  · rintro ⟨α, rfl⟩
    rw [← bsPowA_one_eq_a hn0, bsPowA_mul_bsPowA, bsPowA_mul_bsPowA, add_comm]

end PhiOfZAndCentralizer

/-! ### Inner-Twisted Type-I Endomorphism `conjFixedPsiI` -/

section ConjFixedPsiI

private lemma conj_a_eq_bsPowA {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n) :
    u * a 1 n * u⁻¹ =
      bsPowA hn0
        (((localizationScaleUnit n ^ Multiplicative.toAdd (exponentHom 1 n u) :
          (Localization.Away n)ˣ) : Localization.Away n)) := by
  obtain ⟨⟨ν, k⟩, rfl, -⟩ := existsUnique_bsNormalForm hn0 u
  have hk : Multiplicative.toAdd (exponentHom 1 n (bsNormalForm hn0 ν k)) = k := by
    simp
  have ha : a 1 n = bsNormalForm hn0 1 0 := by
    rw [bsNormalForm_def, zpow_zero, mul_one, bsPowA_one_eq_a hn0]
  rw [hk, ha, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul, add_zero]
  have hcoeff :
      ν + (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) * 1 +
          (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) *
            (-ν * (((localizationScaleUnit n ^ (-k) : (Localization.Away n)ˣ) :
              Localization.Away n))) =
        (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) := by
    calc
      ν + (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) * 1 +
          (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) *
            (-ν * (((localizationScaleUnit n ^ (-k) : (Localization.Away n)ˣ) :
              Localization.Away n)))
          = ν + (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) -
              ν * (((localizationScaleUnit n ^ k * localizationScaleUnit n ^ (-k) :
                (Localization.Away n)ˣ) : Localization.Away n)) := by
              rw [Units.val_mul]; ring
      _ = (((localizationScaleUnit n ^ k : (Localization.Away n)ˣ) : Localization.Away n)) := by
            rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]; ring
  rw [hcoeff, add_neg_cancel, bsNormalForm_def, zpow_zero, mul_one]

/-- Defining relation check for the inner-twisted type-I endomorphism sending `a ↦ u * a * u⁻¹`
and `t ↦ a^β * t`. -/
theorem conjFixedPsiI_rel {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    (bsNormalForm hn0 β 1) * (u * a 1 n * u⁻¹) ^ (1 : ℤ) * (bsNormalForm hn0 β 1)⁻¹ =
      (u * a 1 n * u⁻¹) ^ n := by
  rw [conj_a_eq_bsPowA hn0 u, bsNormalForm_def, zpow_one]
  exact typeIEnd_rel hn0 _ β

/-- Inner-twisted type-I endomorphism of `BaumslagSolitar 1 n` (`n ≠ 0`) sending `a 1 n` to
`u * a 1 n * u⁻¹` and `t 1 n` to `bsNormalForm hn0 β 1`. -/
noncomputable def conjFixedPsiI {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) : BaumslagSolitar 1 n →* BaumslagSolitar 1 n :=
  lift (u * a 1 n * u⁻¹) (bsNormalForm hn0 β 1) (conjFixedPsiI_rel hn0 u β)

/-- Unfolding equation for `Papers.arxiv_2602_11031.conjFixedPsiI`. -/
theorem conjFixedPsiI_def {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    conjFixedPsiI hn0 u β =
      lift (u * a 1 n * u⁻¹) (bsNormalForm hn0 β 1) (conjFixedPsiI_rel hn0 u β) := rfl

/-- Evaluation of `Papers.arxiv_2602_11031.conjFixedPsiI` on the base generator `a 1 n`. -/
@[simp, grind =] theorem conjFixedPsiI_a {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    conjFixedPsiI hn0 u β (a 1 n) = u * a 1 n * u⁻¹ := by
  rw [conjFixedPsiI_def, lift_a]

/-- Evaluation of `Papers.arxiv_2602_11031.conjFixedPsiI` on the conjugating generator `t 1 n`.
-/
@[simp, grind =] theorem conjFixedPsiI_t {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    conjFixedPsiI hn0 u β (t 1 n) = bsNormalForm hn0 β 1 := by
  rw [conjFixedPsiI_def, lift_t]

/-- `conjFixedPsiI hn0 u β` equals the type-I endomorphism `typeIEnd hn0 (n ^ k) β` where
`k = Multiplicative.toAdd (exponentHom 1 n u)`. -/
theorem conjFixedPsiI_eq_typeIEnd {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    conjFixedPsiI hn0 u β =
      typeIEnd hn0
        (((localizationScaleUnit n ^ Multiplicative.toAdd (exponentHom 1 n u) :
          (Localization.Away n)ˣ) : Localization.Away n)) β := by
  refine hom_ext ?_ ?_
  · rw [conjFixedPsiI_a, typeIEnd_a, conj_a_eq_bsPowA hn0 u]
  · rw [conjFixedPsiI_t, typeIEnd_t_eq_bsNormalForm]

/-- `conjFixedPsiI hn0 u β` preserves the `t`-exponent homomorphism `exponentHom 1 n`. -/
@[simp, grind =] theorem exponentHom_conjFixedPsiI {n : ℤ} (hn0 : n ≠ 0)
    (u : BaumslagSolitar 1 n) (β : Localization.Away n) (g : BaumslagSolitar 1 n) :
    exponentHom 1 n (conjFixedPsiI hn0 u β g) = exponentHom 1 n g := by
  have hcomp : (exponentHom 1 n).comp (conjFixedPsiI hn0 u β) = exponentHom 1 n := by
    refine hom_ext ?_ ?_
    · simp
    · simp
  exact DFunLike.congr_fun hcomp g

end ConjFixedPsiI

/-! ### Fixed Points in $[a]$ and $\varphi_z$-Twisted Conjugacy -/

section FixedPointsAndTCP

/-- Conjugating `bsNormalForm hn0 β 1` by `u⁻¹` leaves its `exponentHom 1 n` value equal to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem exponentHom_conj_bsNormalForm_one {n : ℤ} (hn0 : n ≠ 0)
    (u : BaumslagSolitar 1 n) (β : Localization.Away n) :
    exponentHom 1 n (u⁻¹ * bsNormalForm hn0 β 1 * u) = Multiplicative.ofAdd 1 := by
  simp [mul_assoc]

/-- The element `z := u⁻¹ * bsNormalForm hn0 β 1 * u` satisfies the defining relation of `phiOfZ`.
-/
theorem tcp_fp_conj_rel {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    (u⁻¹ * bsNormalForm hn0 β 1 * u) * (a 1 n) ^ (1 : ℤ) *
        (u⁻¹ * bsNormalForm hn0 β 1 * u)⁻¹ =
      (a 1 n) ^ n :=
  conj_a_zpow_of_exponentHom_eq_one hn0 (exponentHom_conj_bsNormalForm_one hn0 u β)

/-- Conjugation factorization `conjFixedPsiI hn0 u β g = u * phiOfZ n z hz g * u⁻¹` where
`z = u⁻¹ * bsNormalForm hn0 β 1 * u`. -/
theorem conjFixedPsiI_eq_conj_phiOfZ {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n)
    (hz : (u⁻¹ * bsNormalForm hn0 β 1 * u) * (a 1 n) ^ (1 : ℤ) *
        (u⁻¹ * bsNormalForm hn0 β 1 * u)⁻¹ =
      (a 1 n) ^ n) :
    ∀ g : BaumslagSolitar 1 n,
      conjFixedPsiI hn0 u β g =
        u * phiOfZ n (u⁻¹ * bsNormalForm hn0 β 1 * u) hz g * u⁻¹ := by
  have hhom :
      conjFixedPsiI hn0 u β =
        (MulAut.conj u).toMonoidHom.comp
          (phiOfZ n (u⁻¹ * bsNormalForm hn0 β 1 * u) hz) := by
    refine hom_ext ?_ ?_
    · simp
    · simp [mul_assoc]
  intro g
  simpa [MulAut.conj_apply] using DFunLike.congr_fun hhom g

/-- Generalized characterization of `[a] ∩ Fix(ψ^I)` for arbitrary `u : BaumslagSolitar 1 n` and
`n ∉ {0, 1, -1}`: existence of `w` and `α` solving `u⁻¹ = (phiOfZ n z hz w)⁻¹ * a^α * w`,
non-emptiness of `[a] ∩ Fix(ψ^I)`, and `exponentHom 1 n u = 1` are all equivalent. -/
theorem tcp_fp_general_iff {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (u : BaumslagSolitar 1 n) (β : Localization.Away n) :
    let v := bsNormalForm hn0 β 1
    let ψI := conjFixedPsiI hn0 u β
    let z := u⁻¹ * v * u
    let hz := tcp_fp_conj_rel hn0 u β
    ((∃ (w : BaumslagSolitar 1 n) (α : Localization.Away n),
        u⁻¹ = (phiOfZ n z hz w)⁻¹ * bsPowA hn0 α * w) ↔
      ∃ x : BaumslagSolitar 1 n, IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup ψI) ∧
    ((∃ x : BaumslagSolitar 1 n, IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup ψI) ↔
      exponentHom 1 n u = 1) := by
  intro v ψI z hz
  have hAB :
      (∃ (w : BaumslagSolitar 1 n) (α : Localization.Away n),
          u⁻¹ = (phiOfZ n z hz w)⁻¹ * bsPowA hn0 α * w) ↔
        ∃ x : BaumslagSolitar 1 n, IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup ψI := by
    constructor
    · rintro ⟨w, α, hw⟩
      refine ⟨w⁻¹ * a 1 n * w, isConj_iff.mpr ⟨w⁻¹, by group⟩, ?_⟩
      rw [TauCeti.mem_fixedSubgroup]
      have hconj := conjFixedPsiI_eq_conj_phiOfZ hn0 u β hz (w⁻¹ * a 1 n * w)
      have hmid :
          phiOfZ n z hz (w⁻¹ * a 1 n * w) =
            (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w := by
        simp only [map_mul, map_inv, phiOfZ_a]
      have hright : phiOfZ n z hz w * u⁻¹ = bsPowA hn0 α * w := by
        rw [hw]; group
      have hleft : u * (phiOfZ n z hz w)⁻¹ = w⁻¹ * (bsPowA hn0 α)⁻¹ := by
        have h2 := congrArg Inv.inv hright
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using h2
      have hcomm : bsPowA hn0 α * a 1 n = a 1 n * bsPowA hn0 α :=
        (commute_a_iff_exists_bsPowA hn0 hn1 hnm1 (bsPowA hn0 α)).mpr ⟨α, rfl⟩
      calc
        ψI (w⁻¹ * a 1 n * w)
            = u * ((phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w) * u⁻¹ := by
              rw [show ψI = conjFixedPsiI hn0 u β from rfl, hconj, hmid]
        _ = (u * (phiOfZ n z hz w)⁻¹) * a 1 n * (phiOfZ n z hz w * u⁻¹) := by group
        _ = (w⁻¹ * (bsPowA hn0 α)⁻¹) * a 1 n * (bsPowA hn0 α * w) := by rw [hleft, hright]
        _ = w⁻¹ * ((bsPowA hn0 α)⁻¹ * (a 1 n * bsPowA hn0 α)) * w := by group
        _ = w⁻¹ * ((bsPowA hn0 α)⁻¹ * (bsPowA hn0 α * a 1 n)) * w := by rw [hcomm]
        _ = w⁻¹ * a 1 n * w := by group
    · rintro ⟨x, hconj, hfix⟩
      obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
      let w : BaumslagSolitar 1 n := c⁻¹
      have hfix' : ψI (w⁻¹ * a 1 n * w) = w⁻¹ * a 1 n * w := by
        simpa only [TauCeti.mem_fixedSubgroup, w, inv_inv] using hfix
      have hcalc := conjFixedPsiI_eq_conj_phiOfZ hn0 u β hz (w⁻¹ * a 1 n * w)
      have hmid :
          phiOfZ n z hz (w⁻¹ * a 1 n * w) =
            (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w := by
        simp only [map_mul, map_inv, phiOfZ_a]
      have heq :
          u * (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w * u⁻¹ = w⁻¹ * a 1 n * w := by
        calc
          u * (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w * u⁻¹
              = ψI (w⁻¹ * a 1 n * w) := by
                rw [show ψI = conjFixedPsiI hn0 u β from rfl, hcalc, hmid]; group
          _ = w⁻¹ * a 1 n * w := hfix'
      let g : BaumslagSolitar 1 n := phiOfZ n z hz w * u⁻¹ * w⁻¹
      have hcomm : g * a 1 n = a 1 n * g := by
        have hstep :
            (phiOfZ n z hz w * u⁻¹) *
                (u * (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w * u⁻¹) * w⁻¹ =
              (phiOfZ n z hz w * u⁻¹) * (w⁻¹ * a 1 n * w) * w⁻¹ := by
          rw [heq]
        calc
          g * a 1 n
              = (phiOfZ n z hz w * u⁻¹) * (w⁻¹ * a 1 n * w) * w⁻¹ := by
                dsimp only [g]; group
          _ = (phiOfZ n z hz w * u⁻¹) *
                  (u * (phiOfZ n z hz w)⁻¹ * a 1 n * phiOfZ n z hz w * u⁻¹) * w⁻¹ := hstep.symm
          _ = a 1 n * g := by
                dsimp only [g]; group
      obtain ⟨α, hα⟩ := (commute_a_iff_exists_bsPowA hn0 hn1 hnm1 g).mp hcomm
      refine ⟨w, α, ?_⟩
      calc
        u⁻¹ = (phiOfZ n z hz w)⁻¹ * g * w := by dsimp only [g]; group
        _ = (phiOfZ n z hz w)⁻¹ * bsPowA hn0 α * w := by rw [hα]
  refine ⟨hAB, ⟨fun hB ↦ ?_, fun hu ↦ ?_⟩⟩
  · obtain ⟨w, α, hw⟩ := hAB.mpr hB
    have hphi_exp : ∀ y : BaumslagSolitar 1 n, exponentHom 1 n (phiOfZ n z hz y) =
        exponentHom 1 n y := by
      have hcomp : (exponentHom 1 n).comp (phiOfZ n z hz) = exponentHom 1 n := by
        refine hom_ext ?_ ?_
        · simp
        · simp [z, v]
      exact DFunLike.congr_fun hcomp
    have hexp := congrArg (exponentHom 1 n) hw
    simp only [map_mul, map_inv, hphi_exp, exponentHom_bsPowA, mul_one, inv_mul_cancel] at hexp
    exact inv_eq_one.mp hexp
  · refine ⟨a 1 n, IsConj.refl _, ?_⟩
    rw [TauCeti.mem_fixedSubgroup]
    change conjFixedPsiI hn0 u β (a 1 n) = a 1 n
    rw [conjFixedPsiI_a, conj_a_eq_bsPowA hn0 u, hu, toAdd_one, zpow_zero, Units.val_one,
      bsPowA_one_eq_a hn0]

/-- When `u = bsPowA hn0 ν` and `v = bsNormalForm hn0 β 1`, `(∃ w α, u⁻¹ = (phiOfZ n z hz w)⁻¹ *
a^α * w)` is equivalent to non-emptiness of `[a] ∩ Fix(ψ^I)`. -/
theorem tcp_fp_iff {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (ν β : Localization.Away n) :
    let u := bsPowA hn0 ν
    let v := bsNormalForm hn0 β 1
    let ψI := conjFixedPsiI hn0 u β
    let z := u⁻¹ * v * u
    let hz := tcp_fp_conj_rel hn0 u β
    (∃ (w : BaumslagSolitar 1 n) (α : Localization.Away n),
        u⁻¹ = (phiOfZ n z hz w)⁻¹ * bsPowA hn0 α * w) ↔
      ∃ x : BaumslagSolitar 1 n, IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup ψI :=
  (tcp_fp_general_iff hn0 hn1 hnm1 (bsPowA hn0 ν) β).1

/-- Explicit parameter form of `tcp_fp_iff` with `(m r ℓ q : ℤ)` and `0 ≤ r ≤ q`. -/
theorem tcp_fp_params_iff {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (m r ℓ q : ℤ) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    let ν : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) m *
        (((localizationScaleUnit n ^ (-r) : (Localization.Away n)ˣ) : Localization.Away n))
    let β : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) ℓ *
        (((localizationScaleUnit n ^ (-q) : (Localization.Away n)ˣ) : Localization.Away n))
    let u := bsPowA hn0 ν
    let v := bsNormalForm hn0 β 1
    let ψI := conjFixedPsiI hn0 u β
    let z := u⁻¹ * v * u
    let hz := tcp_fp_conj_rel hn0 u β
    (∃ (w : BaumslagSolitar 1 n) (α : Localization.Away n),
        u⁻¹ = (phiOfZ n z hz w)⁻¹ * bsPowA hn0 α * w) ↔
      ∃ x : BaumslagSolitar 1 n, IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup ψI := by
  intro ν β u v ψI z hz
  let ν' : Localization.Away n :=
    algebraMap ℤ (Localization.Away n) (m * n ^ (q - r).toNat) *
      (((localizationScaleUnit n ^ (-(q.toNat : ℤ)) : (Localization.Away n)ˣ) :
        Localization.Away n))
  have hν_eq : ν = ν' := by
    have hq0 : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (hr0.trans hrq)
    have hqr : ((q - r).toNat : ℤ) = q - r := Int.toNat_of_nonneg (sub_nonneg.mpr hrq)
    dsimp only [ν, ν']
    rw [hq0, map_mul, map_pow, eq_intCast (algebraMap ℤ (Localization.Away n)) n,
      ← val_localizationScaleUnit n, ← Units.val_pow_eq_pow_val, ← zpow_natCast, hqr,
      mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 2
    rw [show (q - r) + -q = -r by ring]
  change
    (∃ (w : BaumslagSolitar 1 n) (α : Localization.Away n),
        (bsPowA hn0 ν)⁻¹ =
          (phiOfZ n ((bsPowA hn0 ν)⁻¹ * bsNormalForm hn0 β 1 * bsPowA hn0 ν)
            (tcp_fp_conj_rel hn0 (bsPowA hn0 ν) β) w)⁻¹ * bsPowA hn0 α * w) ↔
      ∃ x : BaumslagSolitar 1 n,
        IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup (conjFixedPsiI hn0 (bsPowA hn0 ν) β)
  rw [hν_eq]
  exact tcp_fp_iff hn0 hn1 hnm1 ν' β

/-! ### Algorithmic Decidability of the Corollary after `\label{thm: TCP FP}` -/

private lemma primrecPred_tcp_fp_word_general {n : ℤ} (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      let u := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1
      let v := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1
      let w := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2
      let z := u⁻¹ * v * u
      ∃ hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n,
        RightTwistedConj (phiOfZ n z hz) u⁻¹ w := by
  let hq1 : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ q.1 :=
    Primrec.fst
  let hq2 : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ q.2.1 :=
    Primrec.fst.comp Primrec.snd
  let hq3 : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ q.2.2 :=
    Primrec.snd.comp Primrec.snd
  let hq1_inv : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      q.1⁻¹ := FreeGroup.primrec_inv.comp hq1
  let hwt : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      q.1⁻¹ * q.2.1 * q.1 :=
    FreeGroup.primrec₂_mul.comp (FreeGroup.primrec₂_mul.comp hq1_inv hq2) hq1
  let hquad : Primrec fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      ((FreeGroup.of (0 : Fin 2), q.1⁻¹ * q.2.1 * q.1), (q.1⁻¹, q.2.2)) :=
    ((Primrec.const (FreeGroup.of (0 : Fin 2))).pair hwt).pair (hq1_inv.pair hq3)
  have hp1 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      IsBSEndoPair n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) :=
    (primrecPred_isBSEndoPair n).comp (Primrec.fst.comp hquad)
  have hp2 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      decideBSEndoTwistedConj n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) q.1⁻¹ q.2.2 = true :=
    Primrec.eq.comp ((primrec_decideBSEndoTwistedConj n).comp hquad) (Primrec.const true)
  refine (hp1.and hp2).of_eq fun q ↦ ?_
  dsimp only
  have hmk_a :
      PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.of (0 : Fin 2)) = a 1 n := by
    rw [a_def]; rfl
  have hmk_z :
      PresentedGroup.mk {baumslagSolitarRelator 1 n} (q.1⁻¹ * q.2.1 * q.1) =
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
          PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
          PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1 := by
    simp only [map_mul, map_inv]
  have hpair_iff :
      IsBSEndoPair n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) ↔
        ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) *
            (a 1 n) ^ (1 : ℤ) *
          ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ =
          (a 1 n) ^ n := by
    rw [isBSEndoPair_iff, hmk_a, hmk_z, zpow_one]
  constructor
  · rintro ⟨hpair, hdec⟩
    have hz :
        ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) *
            (a 1 n) ^ (1 : ℤ) *
          ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
            PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ =
          (a 1 n) ^ n :=
      hpair_iff.mp hpair
    refine ⟨hz, ?_⟩
    have heq_endo :
        bsEndoOfWords n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) hpair =
          phiOfZ n
            ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
              PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
              PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) hz := by
      refine hom_ext ?_ ?_
      · rw [bsEndoOfWords_a, hmk_a, phiOfZ_a]
      · rw [bsEndoOfWords_t, hmk_z, phiOfZ_t]
    have hconj := (decideBSEndoTwistedConj_eq_true_iff hn1 hnm1
      (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) q.1⁻¹ q.2.2 hpair).mp hdec
    simpa only [heq_endo, map_inv] using hconj
  · rintro ⟨hz, hconj⟩
    have hpair : IsBSEndoPair n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) := hpair_iff.mpr hz
    have heq_endo :
        bsEndoOfWords n (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) hpair =
          phiOfZ n
            ((PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1)⁻¹ *
              PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1 *
              PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) hz := by
      refine hom_ext ?_ ?_
      · rw [bsEndoOfWords_a, hmk_a, phiOfZ_a]
      · rw [bsEndoOfWords_t, hmk_z, phiOfZ_t]
    refine ⟨hpair, ?_⟩
    rw [decideBSEndoTwistedConj_eq_true_iff hn1 hnm1
      (FreeGroup.of 0) (q.1⁻¹ * q.2.1 * q.1) q.1⁻¹ q.2.2 hpair, heq_endo, map_inv]
    exact hconj

/-- **Algorithmic decidability of `\varphi_z`-twisted conjugacy (general word tuple)**: for
`n ≠ ±1`, existence of the defining `\varphi_z` relation together with
`RightTwistedConj (phiOfZ n z hz) u⁻¹ w` is computable on triples `(wu, wv, wα)`. -/
theorem computablePred_tcp_fp_word_general {n : ℤ} (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    ComputablePred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      let u := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1
      let v := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1
      let w := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2
      let z := u⁻¹ * v * u
      ∃ hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n,
        RightTwistedConj (phiOfZ n z hz) u⁻¹ w :=
  (primrecPred_tcp_fp_word_general hn1 hnm1).computablePred

/-- **Algorithmic decidability of `\varphi_z`-twisted conjugacy (valid exponent-balanced input
words)**: for `n ≠ ±1`, checking `|u|_t = 0`, `|v|_t = 1`, `|a^α|_t = 0`, and
`RightTwistedConj (phiOfZ n z hz) u⁻¹ a^α` is computable on triples `(wa_in, wv, wα)`. -/
theorem computablePred_tcp_fp_word {n : ℤ} (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    ComputablePred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      let u := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1
      let v := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1
      let w := PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2
      let z := u⁻¹ * v * u
      exponentHom 1 n u = 1 ∧
        exponentHom 1 n v = Multiplicative.ofAdd 1 ∧
        exponentHom 1 n w = 1 ∧
        ∃ hz : z * (a 1 n) ^ (1 : ℤ) * z⁻¹ = (a 1 n) ^ n,
          RightTwistedConj (phiOfZ n z hz) u⁻¹ w := by
  have hev1 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      (evalBS1Word n q.1).2.2 = 0 :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word n).comp Primrec.fst)))
      (Primrec.const (0 : ℤ))
  have hev2 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      (evalBS1Word n q.2.1).2.2 = 1 :=
    Primrec.eq.comp
      (Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word n).comp
        (Primrec.fst.comp Primrec.snd))))
      (Primrec.const (1 : ℤ))
  have hev3 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      (evalBS1Word n q.2.2).2.2 = 0 :=
    Primrec.eq.comp
      (Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word n).comp
        (Primrec.snd.comp Primrec.snd))))
      (Primrec.const (0 : ℤ))
  refine
    (hev1.and (hev2.and (hev3.and (primrecPred_tcp_fp_word_general hn1 hnm1)))).computablePred.of_eq
      fun q ↦ ?_
  have h1 :
      exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) = 1 ↔
        (evalBS1Word n q.1).2.2 = 0 := by
    rw [exponentHom_mk_eq_evalBS1Word]
    exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ by rw [h]; rfl⟩
  have h2 :
      exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1) =
          Multiplicative.ofAdd 1 ↔
        (evalBS1Word n q.2.1).2.2 = 1 := by
    rw [exponentHom_mk_eq_evalBS1Word]
    exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ by rw [h]⟩
  have h3 :
      exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2) = 1 ↔
        (evalBS1Word n q.2.2).2.2 = 0 := by
    rw [exponentHom_mk_eq_evalBS1Word]
    exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ by rw [h]; rfl⟩
  simp only [h1, h2, h3]

/-- **Decidability of `[a] ∩ Fix(ψ^I) ≠ ∅` for general words `(wu, wv)` with `|wv|_t = 1`**: for
`n ∉ {0, 1, -1}`, existence of `β` with `bsNormalForm hn0 β 1 = mk wv` and
`x ∈ [a] ∩ Fix(conjFixedPsiI hn0 (mk wu) β)` is computable. -/
theorem computablePred_inter_conj_a_fixedSubgroup {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hnm1 : n ≠ -1) :
    ComputablePred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      ∃ β : Localization.Away n,
        bsNormalForm hn0 β 1 = PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2 ∧
          ∃ x : BaumslagSolitar 1 n,
            IsConj (a 1 n) x ∧
              x ∈ TauCeti.fixedSubgroup
                (conjFixedPsiI hn0 (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) β) := by
  have hev1 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      (evalBS1Word n q.1).2.2 = 0 :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word n).comp Primrec.fst)))
      (Primrec.const (0 : ℤ))
  have hev2 : PrimrecPred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      (evalBS1Word n q.2).2.2 = 1 :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word n).comp Primrec.snd)))
      (Primrec.const (1 : ℤ))
  refine (hev2.and hev1).computablePred.of_eq fun q ↦ ?_
  constructor
  · rintro ⟨hv, hu⟩
    obtain ⟨⟨β, c⟩, hnf, -⟩ :=
      existsUnique_bsNormalForm hn0 (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2)
    have hc : c = 1 := by
      have hexp := congrArg (exponentHom 1 n) hnf
      rw [exponentHom_bsNormalForm, exponentHom_mk_eq_evalBS1Word, hv] at hexp
      exact Multiplicative.ofAdd.injective hexp
    subst hc
    refine ⟨β, hnf, ?_⟩
    refine (tcp_fp_general_iff hn0 hn1 hnm1
      (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) β).2.mpr ?_
    rw [exponentHom_mk_eq_evalBS1Word, hu]
    rfl
  · rintro ⟨β, hβ, hx⟩
    have hv : (evalBS1Word n q.2).2.2 = 1 := by
      have hexp := congrArg (exponentHom 1 n) hβ
      rw [exponentHom_bsNormalForm, exponentHom_mk_eq_evalBS1Word] at hexp
      exact Multiplicative.ofAdd.injective hexp.symm
    have hu_exp : exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) = 1 :=
      (tcp_fp_general_iff hn0 hn1 hnm1
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) β).2.mp hx
    rw [exponentHom_mk_eq_evalBS1Word] at hu_exp
    exact ⟨hv, Multiplicative.ofAdd.injective hu_exp⟩

/-- **Decidability of `[a] ∩ Fix(ψ^I) ≠ ∅` under `u = a^ν` (`|wu|_t = 0`, `|wv|_t = 1`)**: for
`n ∉ {0, 1, -1}`, the combined condition on `(wu, wv)` is computable. -/
theorem computablePred_inter_conj_a_fixedSubgroup_powA {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hnm1 : n ≠ -1) :
    ComputablePred fun q : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) = 1 ∧
        ∃ β : Localization.Away n,
          bsNormalForm hn0 β 1 = PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2 ∧
            ∃ x : BaumslagSolitar 1 n,
              IsConj (a 1 n) x ∧
                x ∈ TauCeti.fixedSubgroup
                  (conjFixedPsiI hn0 (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) β) := by
  refine (computablePred_inter_conj_a_fixedSubgroup hn0 hn1 hnm1).of_eq fun q ↦ ?_
  refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rcases h with ⟨β, _, hx⟩
  exact (tcp_fp_general_iff hn0 hn1 hnm1
    (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.1) β).2.mp hx

/-- Fixed-`α` sufficiency criterion for `[a] ∩ Fix(conjFixedPsiI hn0 u β)`: if `u⁻¹` and
`bsPowA hn0 α` are right-twisted conjugate under `phiOfZ n (u⁻¹ * bsNormalForm hn0 β 1 * u) hz`,
then `[a] ∩ Fix(conjFixedPsiI hn0 u β)` is non-empty. -/
theorem inter_conj_a_fixedSubgroup_of_rightTwistedConj {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (hnm1 : n ≠ -1) (u : BaumslagSolitar 1 n) (β α : Localization.Away n)
    (h : RightTwistedConj
      (phiOfZ n (u⁻¹ * bsNormalForm hn0 β 1 * u) (tcp_fp_conj_rel hn0 u β))
      u⁻¹ (bsPowA hn0 α)) :
    ∃ x : BaumslagSolitar 1 n,
      IsConj (a 1 n) x ∧ x ∈ TauCeti.fixedSubgroup (conjFixedPsiI hn0 u β) := by
  obtain ⟨w, hw⟩ := (rightTwistedConj_iff _).mp h.symm
  exact (tcp_fp_general_iff hn0 hn1 hnm1 u β).1.mp ⟨w, α, hw⟩

end FixedPointsAndTCP

/-! ### Construction `\label{con: main con}` and Observation `\label{obs: WFP}` -/

section ConstructionAndObservation

/-- Existence and uniqueness of `β' : Localization.Away n` such that
`u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1`. -/
theorem exists_beta'_conj_t_eq {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β : Localization.Away n) :
    ∃! β' : Localization.Away n, u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1 := by
  obtain ⟨⟨β', c⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 (u⁻¹ * bsNormalForm hn0 β 1 * u)
  have hexp := congrArg (exponentHom 1 n) hnf
  rw [exponentHom_bsNormalForm, exponentHom_conj_bsNormalForm_one hn0 u β] at hexp
  have hc : c = 1 := Multiplicative.ofAdd.injective hexp
  subst hc
  refine ⟨β', hnf.symm, fun β'' hβ'' ↦ ?_⟩
  exact ((bsNormalForm_inj hn0).mp (hβ''.symm.trans hnf.symm)).1

/-- Explicit normal-form action of `conjFixedPsiI hn0 u β`: when
`u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1`,
`conjFixedPsiI hn0 u β (bsNormalForm hn0 γ d)` equals
`u * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * u⁻¹`. -/
theorem conjFixedPsiI_bsNormalForm {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β β' : Localization.Away n)
    (hz : u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1)
    (γ : Localization.Away n) (d : ℤ) :
    conjFixedPsiI hn0 u β (bsNormalForm hn0 γ d) =
      u * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * u⁻¹ := by
  rw [conjFixedPsiI_eq_conj_phiOfZ hn0 u β (tcp_fp_conj_rel hn0 u β),
    phiOfZ_eq_typeIEnd hn0 β' hz, typeIEnd_bsNormalForm, mul_one]

/-- Characterization of weakly fixed points of `conjFixedPsiI hn0 u β`:
`g` is a weakly fixed point of `conjFixedPsiI hn0 u β` if and only if `g = bsNormalForm hn0 γ d`
and there exists a fixed point `bsNormalForm hn0 α d` of `conjFixedPsiI hn0 u β` conjugate to
`bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d`. -/
theorem isWeaklyFixedPoint_conjFixedPsiI_iff {n : ℤ} (hn0 : n ≠ 0)
    (u : BaumslagSolitar 1 n) (β β' : Localization.Away n)
    (hz : u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1)
    (g : BaumslagSolitar 1 n) :
    IsWeaklyFixedPoint (conjFixedPsiI hn0 u β) g ↔
      ∃ (γ α : Localization.Away n) (d : ℤ),
        g = bsNormalForm hn0 γ d ∧
        bsNormalForm hn0 α d ∈ TauCeti.fixedSubgroup (conjFixedPsiI hn0 u β) ∧
        IsConj (bsNormalForm hn0 α d) (bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d) := by
  rw [isWeaklyFixedPoint_iff]
  constructor
  · rintro ⟨f, hf, hconj⟩
    obtain ⟨⟨γ, d⟩, hg, -⟩ := existsUnique_bsNormalForm hn0 g
    obtain ⟨⟨α, c⟩, hf_eq, -⟩ := existsUnique_bsNormalForm hn0 f
    rw [← hg, conjFixedPsiI_bsNormalForm hn0 u β β' hz] at hconj
    rw [← hf_eq] at hf hconj
    have hconj' :
        IsConj (bsNormalForm hn0 α c) (bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d) :=
      hconj.trans (isConj_iff.mpr ⟨u⁻¹, by group⟩)
    have hc : c = d := by
      obtain ⟨q, hq⟩ := isConj_iff.mp hconj'
      have hexp := congrArg (exponentHom 1 n) hq
      simp only [map_mul, map_inv, exponentHom_bsNormalForm, mul_inv_cancel_comm] at hexp
      exact Multiplicative.ofAdd.injective hexp
    rw [hc] at hf hconj'
    exact ⟨γ, α, d, hg.symm, hf, hconj'⟩
  · rintro ⟨γ, α, d, rfl, hfix, hconj⟩
    refine ⟨bsNormalForm hn0 α d, hfix, ?_⟩
    rw [conjFixedPsiI_bsNormalForm hn0 u β β' hz]
    exact hconj.trans (isConj_iff.mpr ⟨u, rfl⟩)

end ConstructionAndObservation

/-! ### Sharp Repaired Proposition `\label{prop: TCP WFP}` and Final Corollary -/

section RepairedTCPWFP

/-- Exponent matching for inner-twisted weakly fixed elements: if `bsNormalForm hn0 α d` is fixed
by `conjFixedPsiI hn0 u β` and
`conjFixedPsiI hn0 u β (g₁⁻¹ * g₂ * g₁) = g₁⁻¹ * bsNormalForm hn0 α d * g₁`,
then `g₂ = bsNormalForm hn0 γ d` for some `γ : Localization.Away n`. -/
theorem tcp_wfp_exponent_eq {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β α : Localization.Away n) (d : ℤ) (g₁ g₂ : BaumslagSolitar 1 n)
    (hfix : bsNormalForm hn0 α d ∈ TauCeti.fixedSubgroup (conjFixedPsiI hn0 u β))
    (heq : conjFixedPsiI hn0 u β (g₁⁻¹ * g₂ * g₁) = g₁⁻¹ * bsNormalForm hn0 α d * g₁) :
    ∃ γ : Localization.Away n, g₂ = bsNormalForm hn0 γ d := by
  have heq' :
      conjFixedPsiI hn0 u β (g₁⁻¹ * g₂ * g₁) =
        g₁⁻¹ * conjFixedPsiI hn0 u β (bsNormalForm hn0 α d) * g₁ := by
    simpa only [TauCeti.mem_fixedSubgroup.mp hfix] using heq
  have hexp := congrArg (exponentHom 1 n) heq'
  simp only [exponentHom_conjFixedPsiI, map_mul, map_inv, exponentHom_bsNormalForm,
    inv_mul_cancel_comm] at hexp
  obtain ⟨⟨γ, c⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 g₂
  rw [← hnf, exponentHom_bsNormalForm] at hexp
  have hc : c = d := Multiplicative.ofAdd.injective hexp
  subst hc
  exact ⟨γ, hnf.symm⟩

/-- Sharp centralizer-coset shift for weakly fixed points of `conjFixedPsiI`: for any right
conjugator `g'` satisfying `(g')⁻¹ * y * g' = bsNormalForm hn0 α d` (where
`y = bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d`), the discrepancy
`h := phiOfZ n x hx g₁ * u⁻¹ * g₁⁻¹ * (g')⁻¹` lies in `Subgroup.centralizer {y}`, so the
centralizer-shifted conjugator `g'' := h * g'` satisfies BOTH
`(g'')⁻¹ * y * g'' = bsNormalForm hn0 α d` and `u⁻¹ = (phiOfZ n x hx g₁)⁻¹ * g'' * g₁`. -/
theorem tcp_wfp_centralizer_coset {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β β' α γ : Localization.Away n) (d : ℤ) (g₁ g' : BaumslagSolitar 1 n)
    (hz : u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1)
    (heq : conjFixedPsiI hn0 u β (g₁⁻¹ * bsNormalForm hn0 γ d * g₁) =
      g₁⁻¹ * bsNormalForm hn0 α d * g₁)
    (hg' : (g')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g' =
      bsNormalForm hn0 α d) :
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    let y := bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d
    let h := phiOfZ n x hx g₁ * u⁻¹ * g₁⁻¹ * (g')⁻¹
    let g'' := h * g'
    h ∈ Subgroup.centralizer ({y} : Set (BaumslagSolitar 1 n)) ∧
      (g'')⁻¹ * y * g'' = bsNormalForm hn0 α d ∧
      u⁻¹ = (phiOfZ n x hx g₁)⁻¹ * g'' * g₁ := by
  intro x hx y h g''
  have hpsi_g₁ : conjFixedPsiI hn0 u β g₁ = u * phiOfZ n x hx g₁ * u⁻¹ :=
    conjFixedPsiI_eq_conj_phiOfZ hn0 u β hx g₁
  have hpsi_g₂ : conjFixedPsiI hn0 u β (bsNormalForm hn0 γ d) = u * y * u⁻¹ :=
    conjFixedPsiI_bsNormalForm hn0 u β β' hz γ d
  have hlhs :
      conjFixedPsiI hn0 u β (g₁⁻¹ * bsNormalForm hn0 γ d * g₁) =
        u * (phiOfZ n x hx g₁)⁻¹ * y * phiOfZ n x hx g₁ * u⁻¹ := by
    rw [map_mul, map_mul, map_inv, hpsi_g₁, hpsi_g₂]
    group
  have hrhs :
      g₁⁻¹ * bsNormalForm hn0 α d * g₁ = g₁⁻¹ * (g')⁻¹ * y * g' * g₁ := by
    dsimp only [y]
    rw [← hg']
    group
  have heq_y :
      u * (phiOfZ n x hx g₁)⁻¹ * y * phiOfZ n x hx g₁ * u⁻¹ =
        g₁⁻¹ * (g')⁻¹ * y * g' * g₁ :=
    hlhs.symm.trans (heq.trans hrhs)
  have hcomm : y * h = h * y := by
    have hconj_h : h * y * h⁻¹ = y := by
      calc
        h * y * h⁻¹
            = (phiOfZ n x hx g₁ * u⁻¹) * (g₁⁻¹ * (g')⁻¹ * y * g' * g₁) *
                (u * (phiOfZ n x hx g₁)⁻¹) := by
              dsimp only [h]; group
        _ = (phiOfZ n x hx g₁ * u⁻¹) *
                (u * (phiOfZ n x hx g₁)⁻¹ * y * phiOfZ n x hx g₁ * u⁻¹) *
                (u * (phiOfZ n x hx g₁)⁻¹) := by rw [← heq_y]
        _ = y := by group
    calc
      y * h = (h * y * h⁻¹) * h := by rw [hconj_h]
      _ = h * y := by group
  have hmem : h ∈ Subgroup.centralizer ({y} : Set (BaumslagSolitar 1 n)) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro m rfl
    exact hcomm
  refine ⟨hmem, ?_, ?_⟩
  · have hg''_eq : g'' = phiOfZ n x hx g₁ * u⁻¹ * g₁⁻¹ := by
      dsimp only [g'', h]; group
    calc
      (g'')⁻¹ * y * g''
          = (g')⁻¹ * (h⁻¹ * y * h) * g' := by dsimp only [g'']; group
      _ = (g')⁻¹ * y * g' := by
            have hconj_inv : h⁻¹ * y * h = y := by
              calc
                h⁻¹ * y * h = h⁻¹ * (y * h) := by group
                _ = h⁻¹ * (h * y) := by rw [hcomm]
                _ = y := by group
            rw [hconj_inv]
      _ = bsNormalForm hn0 α d := hg'
  · dsimp only [g'', h]; group

/-- Sharp twisted-conjugacy characterization for inner-twisted weakly fixed elements: given
`bsNormalForm hn0 α d ∈ Fix(conjFixedPsiI)` and
`conjFixedPsiI hn0 u β (g₁⁻¹ * g₂ * g₁) = g₁⁻¹ * bsNormalForm hn0 α d * g₁`, there exist
`γ : Localization.Away n` and `g'' : BaumslagSolitar 1 n` such that `g₂ = bsNormalForm hn0 γ d`,
`(g'')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g'' = bsNormalForm hn0 α d`,
`u⁻¹ = (phiOfZ n x hx g₁)⁻¹ * g'' * g₁`, and `RightTwistedConj (phiOfZ n x hx) u⁻¹ g''`.
-/
theorem tcp_wfp_repaired {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β β' α : Localization.Away n) (d : ℤ) (g₁ g₂ : BaumslagSolitar 1 n)
    (hz : u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1)
    (hfix : bsNormalForm hn0 α d ∈ TauCeti.fixedSubgroup (conjFixedPsiI hn0 u β))
    (heq : conjFixedPsiI hn0 u β (g₁⁻¹ * g₂ * g₁) = g₁⁻¹ * bsNormalForm hn0 α d * g₁) :
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    ∃ (γ : Localization.Away n) (g'' : BaumslagSolitar 1 n),
      g₂ = bsNormalForm hn0 γ d ∧
      (g'')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g'' =
        bsNormalForm hn0 α d ∧
      u⁻¹ = (phiOfZ n x hx g₁)⁻¹ * g'' * g₁ ∧
      RightTwistedConj (phiOfZ n x hx) u⁻¹ g'' := by
  intro x hx
  obtain ⟨γ, rfl⟩ := tcp_wfp_exponent_eq hn0 u β α d g₁ g₂ hfix heq
  let g' : BaumslagSolitar 1 n := phiOfZ n x hx g₁ * u⁻¹ * g₁⁻¹
  have hg' :
      (g')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g' = bsNormalForm hn0 α d := by
    have hpsi_g₁ : conjFixedPsiI hn0 u β g₁ = u * phiOfZ n x hx g₁ * u⁻¹ :=
      conjFixedPsiI_eq_conj_phiOfZ hn0 u β hx g₁
    have hpsi_g₂ :
        conjFixedPsiI hn0 u β (bsNormalForm hn0 γ d) =
          u * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * u⁻¹ :=
      conjFixedPsiI_bsNormalForm hn0 u β β' hz γ d
    have heq' :
        u * (phiOfZ n x hx g₁)⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d *
            phiOfZ n x hx g₁ * u⁻¹ =
          g₁⁻¹ * bsNormalForm hn0 α d * g₁ := by
      calc
        u * (phiOfZ n x hx g₁)⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d *
            phiOfZ n x hx g₁ * u⁻¹
            = conjFixedPsiI hn0 u β (g₁⁻¹ * bsNormalForm hn0 γ d * g₁) := by
              rw [map_mul, map_mul, map_inv, hpsi_g₁, hpsi_g₂]; group
        _ = g₁⁻¹ * bsNormalForm hn0 α d * g₁ := heq
    calc
      (g')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g'
          = g₁ * (u * (phiOfZ n x hx g₁)⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d *
              phiOfZ n x hx g₁ * u⁻¹) * g₁⁻¹ := by
            dsimp only [g']; group
      _ = g₁ * (g₁⁻¹ * bsNormalForm hn0 α d * g₁) * g₁⁻¹ := by rw [heq']
      _ = bsNormalForm hn0 α d := by group
  obtain ⟨_, hg''_conj, hg''_tw⟩ :=
    tcp_wfp_centralizer_coset hn0 u β β' α γ d g₁ g' hz heq hg'
  refine ⟨γ, _, rfl, hg''_conj, hg''_tw, ?_⟩
  exact RightTwistedConj.symm ⟨g₁, hg''_tw⟩

/-- Sharp twisted-conjugacy characterization for weakly outer fixed points of `conjFixedPsiI`: if
`w` is a weakly outer fixed point of `conjFixedPsiI hn0 u β` relative to `bsNormalForm hn0 α d`,
then there exist `γ : Localization.Away n` and `g, g'' : BaumslagSolitar 1 n` such that
`w = bsNormalForm hn0 γ d`,
`(g'')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g'' = bsNormalForm hn0 α d`,
`u⁻¹ = (phiOfZ n x hx g)⁻¹ * g'' * g`, and `RightTwistedConj (phiOfZ n x hx) u⁻¹ g''`.
-/
theorem tcp_wfop_cor_repaired {n : ℤ} (hn0 : n ≠ 0) (u : BaumslagSolitar 1 n)
    (β β' α : Localization.Away n) (d : ℤ) (w : BaumslagSolitar 1 n)
    (hz : u⁻¹ * bsNormalForm hn0 β 1 * u = bsNormalForm hn0 β' 1)
    (hw : IsWeaklyOuterFixedPointRel (conjFixedPsiI hn0 u β)
      (bsNormalForm hn0 α d) w) :
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    ∃ (γ : Localization.Away n) (g g'' : BaumslagSolitar 1 n),
      w = bsNormalForm hn0 γ d ∧
      (g'')⁻¹ * bsNormalForm hn0 (γ + geomSumPow n 1 d * β') d * g'' =
        bsNormalForm hn0 α d ∧
      u⁻¹ = (phiOfZ n x hx g)⁻¹ * g'' * g ∧
      RightTwistedConj (phiOfZ n x hx) u⁻¹ g'' := by
  intro x hx
  obtain ⟨hfix, g, hg⟩ := (isWeaklyOuterFixedPointRel_iff _).mp hw
  obtain ⟨γ, g'', hw_eq, hg''1, hg''2, hg''3⟩ :=
    tcp_wfp_repaired hn0 u β β' α d g w hz hfix hg
  exact ⟨γ, g, g'', hw_eq, hg''1, hg''2, hg''3⟩

end RepairedTCPWFP

/-! ### Intended-Domain Non-Vacuity and Centralizer-Shift Separation Witness -/

section Witnesses

/-- Intended-domain non-vacuity and sharpness witness in `BaumslagSolitar 1 2`:
taking `u = a 1 2 * t 1 2`, `β = 1`, `f = (a 1 2)⁻¹ * t 1 2`, `w = t 1 2` (`w ≠ f`), and
`g = (a 1 2) ^ (-2 : ℤ)` (`g ≠ 1`):
1. `w` is a nontrivial weakly outer fixed point of `conjFixedPsiI hn0 u 1` relative to `f`;
2. `g' := (a 1 2) ^ (-2 : ℤ)` conjugates `y = bsNormalForm hn0 1 1` to `f`, yet fails
   `u⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g' * g` because
   `h := phiOfZ 2 x hx g * u⁻¹ * g⁻¹ * (g')⁻¹ = y⁻¹ ≠ 1` is a nontrivial element of
   `Subgroup.centralizer {y}`;
3. `g'' := h * g'` satisfies both the conjugacy condition and the repaired twisted-conjugacy
   equations `u⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g'' * g` and `RightTwistedConj (phiOfZ 2 x hx) u⁻¹ g''`.
-/
theorem outerFixedPoints_bs_two_witness :
    let hn0 : (2 : ℤ) ≠ 0 := by decide
    let u : BaumslagSolitar 1 2 := bsNormalForm hn0 1 1
    let β : Localization.Away (2 : ℤ) := 1
    let ψI := conjFixedPsiI hn0 u β
    let f : BaumslagSolitar 1 2 := bsNormalForm hn0 (-1) 1
    let w : BaumslagSolitar 1 2 := bsNormalForm hn0 0 1
    let g : BaumslagSolitar 1 2 := (a 1 2) ^ (-2 : ℤ)
    let g' : BaumslagSolitar 1 2 := (a 1 2) ^ (-2 : ℤ)
    let x := u⁻¹ * bsNormalForm hn0 β 1 * u
    let hx := tcp_fp_conj_rel hn0 u β
    let y := bsNormalForm hn0 (0 + geomSumPow 2 1 1 * β) 1
    let h := phiOfZ 2 x hx g * u⁻¹ * g⁻¹ * (g')⁻¹
    let g'' := h * g'
    Nontrivial (BaumslagSolitar 1 2) ∧
      w ≠ f ∧
      g ≠ 1 ∧
      IsWeaklyOuterFixedPointRel ψI f w ∧
      (g')⁻¹ * y * g' = f ∧
      u⁻¹ ≠ (phiOfZ 2 x hx g)⁻¹ * g' * g ∧
      h ≠ 1 ∧
      h ∈ Subgroup.centralizer ({y} : Set (BaumslagSolitar 1 2)) ∧
      (g'')⁻¹ * y * g'' = f ∧
      u⁻¹ = (phiOfZ 2 x hx g)⁻¹ * g'' * g ∧
      RightTwistedConj (phiOfZ 2 x hx) u⁻¹ g'' := by
  intro hn0 u β ψI f w g g' x hx y h g''
  have hnt : Nontrivial (BaumslagSolitar 1 2) := wordNormalForm_witness.1
  have hw_ne_f : w ≠ f := by
    intro heq
    obtain ⟨h01, -⟩ := (bsNormalForm_inj hn0).mp heq
    have hrat := congrArg (localizationToRat hn0) h01
    norm_num at hrat
  have hg_nf : g = bsNormalForm hn0 (-2) 0 := by
    change (a 1 2) ^ (-2 : ℤ) = bsNormalForm hn0 (-2) 0
    rw [bsNormalForm_def, zpow_zero, mul_one, ← bsPowA_intCast hn0 (-2), Int.cast_neg,
      Int.cast_ofNat]
  have hg_ne_1 : g ≠ 1 := by
    rw [hg_nf, ← bsNormalForm_one hn0]
    intro heq
    obtain ⟨h20, -⟩ := (bsNormalForm_inj hn0).mp heq
    have hrat := congrArg (localizationToRat hn0) h20
    simp only [map_neg, map_ofNat, map_zero] at hrat
    norm_num at hrat
  have hx_eq : x = bsNormalForm hn0 1 1 := by
    dsimp only [x, u, β]
    group
  have hphi_eq : phiOfZ 2 x hx = typeIEnd hn0 1 1 :=
    phiOfZ_eq_typeIEnd hn0 1 hx_eq hx
  have hphi_g : phiOfZ 2 x hx g = bsNormalForm hn0 (-2) 0 := by
    rw [hphi_eq, hg_nf, typeIEnd_bsNormalForm, geomSumPow_zero_right, zero_mul, add_zero, mul_one]
  have hpsi_eq : ψI = typeIEnd hn0 2 1 := by
    change conjFixedPsiI hn0 (bsNormalForm hn0 1 1) 1 = typeIEnd hn0 2 1
    rw [conjFixedPsiI_eq_typeIEnd]
    simp only [exponentHom_bsNormalForm, toAdd_ofAdd, zpow_one, val_localizationScaleUnit,
      Int.cast_ofNat]
  have hfix : f ∈ TauCeti.fixedSubgroup ψI := by
    rw [TauCeti.mem_fixedSubgroup, hpsi_eq]
    dsimp only [f]
    rw [typeIEnd_bsNormalForm, geomSumPow_one_right, one_mul]
    congr 1
    ring
  have hconj_eq : ψI (g⁻¹ * w * g) = g⁻¹ * f * g := by
    have hgw : g⁻¹ * w * g = bsNormalForm hn0 (-2) 1 := by
      rw [hg_nf, bsNormalForm_inv]
      dsimp only [w]
      rw [bsNormalForm_mul, bsNormalForm_mul]
      congr 1
      apply localizationToRat_injective hn0
      simp only [map_add, map_mul, map_neg, map_ofNat, map_zero, localizationToRat_scaleUnit_zpow]
      norm_num
    have hgf : g⁻¹ * f * g = bsNormalForm hn0 (-3) 1 := by
      rw [hg_nf, bsNormalForm_inv]
      dsimp only [f]
      rw [bsNormalForm_mul, bsNormalForm_mul]
      congr 1
      apply localizationToRat_injective hn0
      simp only [map_add, map_mul, map_neg, map_ofNat, map_one, localizationToRat_scaleUnit_zpow]
      norm_num
    rw [hgw, hgf, hpsi_eq, typeIEnd_bsNormalForm, geomSumPow_one_right, one_mul]
    congr 1
    ring
  have hwo : IsWeaklyOuterFixedPointRel ψI f w := ⟨hfix, g, hconj_eq⟩
  have hy_eq : y = bsNormalForm hn0 1 1 := by
    dsimp only [y, β]
    rw [geomSumPow_one_right, one_mul, zero_add]
  have hg'_eq : (g')⁻¹ * y * g' = f := by
    have hg'_nf : g' = bsNormalForm hn0 (-2) 0 := hg_nf
    rw [hg'_nf, hy_eq, bsNormalForm_inv, bsNormalForm_mul, bsNormalForm_mul]
    dsimp only [f]
    congr 1
    apply localizationToRat_injective hn0
    simp only [map_add, map_mul, map_neg, map_ofNat, map_one, localizationToRat_scaleUnit_zpow]
    norm_num
  have hcoset :=
    tcp_wfp_centralizer_coset hn0 u β 1 (-1) 0 1 g g' hx_eq
      (by simpa only [w] using hconj_eq) (by simpa only [y] using hg'_eq)
  rcases hcoset with ⟨hmem, hg''1, hg''2⟩
  have h_eq_y_inv : h = y⁻¹ := by
    let inv2 : Localization.Away (2 : ℤ) :=
      (((localizationScaleUnit 2 ^ (-1 : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
        Localization.Away (2 : ℤ)))
    have hy_inv : y⁻¹ = bsNormalForm hn0 (-inv2) (-1) := by
      rw [hy_eq, bsNormalForm_inv]
      simp [inv2]
    have hu_inv : u⁻¹ = bsNormalForm hn0 (-inv2) (-1) := by
      change (bsNormalForm hn0 1 1)⁻¹ = bsNormalForm hn0 (-inv2) (-1)
      rw [bsNormalForm_inv]
      simp [inv2]
    have hg_inv : g⁻¹ = bsNormalForm hn0 2 0 := by
      rw [hg_nf, bsNormalForm_inv]
      simp
    change phiOfZ 2 x hx g * u⁻¹ * g⁻¹ * g⁻¹ = y⁻¹
    rw [hphi_g, hu_inv, hg_inv, bsNormalForm_mul, bsNormalForm_mul, bsNormalForm_mul, hy_inv]
    congr 1
    apply localizationToRat_injective hn0
    simp only [inv2, map_add, map_mul, map_neg, map_ofNat, localizationToRat_scaleUnit_zpow]
    norm_num
  have hh_ne_1 : h ≠ 1 := by
    rw [h_eq_y_inv, inv_ne_one, hy_eq, ← bsNormalForm_one hn0]
    intro heq
    obtain ⟨h10, -⟩ := (bsNormalForm_inj hn0).mp heq
    have hrat := congrArg (localizationToRat hn0) h10
    norm_num at hrat
  have hne_g' : u⁻¹ ≠ (phiOfZ 2 x hx g)⁻¹ * g' * g := by
    intro heq
    have hh1 : h = 1 := by
      dsimp only [h]
      rw [heq]
      group
    exact hh_ne_1 hh1
  have hg''_tw : RightTwistedConj (phiOfZ 2 x hx) u⁻¹ g'' :=
    RightTwistedConj.symm ⟨g, hg''2⟩
  exact ⟨hnt, hw_ne_f, hg_ne_1, hwo, hg'_eq, hne_g', hh_ne_1, hmem, hg''1, hg''2, hg''_tw⟩

end Witnesses

end Papers.arxiv_2602_11031

end
