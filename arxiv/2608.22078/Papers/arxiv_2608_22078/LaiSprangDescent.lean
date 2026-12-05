module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dzmitry Badziahin, Volodymyr Pavlenkov,
   and Evgeniy Zorin, "Positive Logarithmic Hausdorff Measures of Exceptional Sets for the
   $p$-adic and $t$-adic Littlewood Conjectures", arXiv:2608.22078 (v1),
   https://arxiv.org/abs/2608.22078v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.MahlerLittlewood
public import Papers.arxiv_2608_22078.TAdicSpace

/-!
# Lai–Sprang Parametrized Series and Uniform Diophantine Descent in Odd Characteristic

Formalizes the odd-characteristic Lai–Sprang parametrized family
$\mathcal{C}_q = \{\Lambda_{\mathbf{a}}\} \subseteq \mathbb{I}_q$, quadratic non-residue set $Z$,
branching count $B = (q - 1)^d$, critical logarithmic Hausdorff exponent
$A_q = \frac{q - 1}{2}\log_2(q - 1)$, dyadic Laurent expansions and Vandermonde parameter
determination, the squaring functional equation
$\Lambda_{\mathbf{a}}(t) = \Lambda_{\sigma\mathbf{a}}(t^2) + \sum_{\zeta \in Z} a_{0,\zeta}
\frac{t}{t^2 - \zeta}$, and the Uniform Counterexample Lemma
$\inf_{0 \neq M \in \mathbb{F}_q[t],\, m \ge 0} |M|\,|\langle M t^m \Lambda_{\mathbf{a}}\rangle|
\ge q^{-2(q-1)}$ from Section 3.2 of Badziahin, Pavlenkov, and Zorin (`arXiv:2608.22078v1`).

## Main declarations

- `LaurentSeries.halfCardSubOne`, `LaurentSeries.quadNonresidues`,
  `LaurentSeries.three_le_card_of_odd`, `LaurentSeries.one_le_halfCardSubOne`,
  `LaurentSeries.two_mul_halfCardSubOne`, `LaurentSeries.two_ne_zero_of_odd`,
  `LaurentSeries.mem_quadNonresidues_iff_not_isSquare`, `LaurentSeries.card_quadNonresidues`,
  `LaurentSeries.nonempty_quadNonresidues`, `LaurentSeries.prod_X_sub_C_quadNonresidues`,
  `LaurentSeries.laiSprangBranchCount`, `LaurentSeries.laiSprangExp`,
  `LaurentSeries.laiSprangExp_eq_logb_branchCount`, `LaurentSeries.two_rpow_laiSprangExp`,
  `LaurentSeries.one_le_laiSprangExp`, `LaurentSeries.one_lt_laiSprangExp_of_five_le`,
  `LaurentSeries.laiSprangExp_zmod3`, `LaurentSeries.laiSprangExp_zmod5`,
  `LaurentSeries.laiSprangExp_zmod7`, `LaurentSeries.laiSprangExp_of_card_eq_nine`
- `LaurentSeries.LaiSprangParams`, `LaurentSeries.natCard_quadNonresidues_arrow_units`,
  `LaurentSeries.card_quadNonresidues_arrow_units`, `LaurentSeries.laiSprangTerm`,
  `LaurentSeries.series_laiSprangTerm`, `LaurentSeries.coeff_laiSprangTerm_dyadic`,
  `LaurentSeries.coeff_laiSprangTerm_of_forall_ne`, `LaurentSeries.norm_laiSprangTerm`,
  `LaurentSeries.laiSprangBlock`, `LaurentSeries.norm_laiSprangBlock_le`,
  `LaurentSeries.summable_laiSprangBlock`, `LaurentSeries.laiSprangSeries`,
  `LaurentSeries.laiSprangFamily`, `LaurentSeries.coeff_laiSprangSeries_dyadic`,
  `LaurentSeries.laiSprangParams_eq_of_dyadic_coeff_eq`, `LaurentSeries.laiSprangSeries_injective`,
  `LaurentSeries.laiSprangParams_eq_of_mem_tAdicCylinder`,
  `LaurentSeries.dist_laiSprangSeries_le_of_eq_lt`, `LaurentSeries.laiSprangParamShift`,
  `LaurentSeries.series_laiSprangSeries_eq_substSq_add`
- `LaurentSeries.no_key_violation_laiSprangSeries`,
  `LaurentSeries.zpow_neg_two_mul_card_sub_one_le_laiSprangSeries`,
  `LaurentSeries.zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries`

## Source correspondence

In `log_hausdorff_measure_Final.tex` (Section 3.2):
- `\label{eq:d-and-Z}`, `\label{eq:Aq}`: `LaurentSeries.halfCardSubOne`,
  `LaurentSeries.quadNonresidues`, `LaurentSeries.three_le_card_of_odd`,
  `LaurentSeries.one_le_halfCardSubOne`, `LaurentSeries.two_mul_halfCardSubOne`,
  `LaurentSeries.two_ne_zero_of_odd`, `LaurentSeries.mem_quadNonresidues_iff_not_isSquare`,
  `LaurentSeries.card_quadNonresidues`, `LaurentSeries.nonempty_quadNonresidues`,
  `LaurentSeries.prod_X_sub_C_quadNonresidues`, `LaurentSeries.laiSprangBranchCount`,
  `LaurentSeries.laiSprangExp`, `LaurentSeries.laiSprangExp_eq_logb_branchCount`,
  `LaurentSeries.two_rpow_laiSprangExp`, `LaurentSeries.one_le_laiSprangExp`,
  `LaurentSeries.one_lt_laiSprangExp_of_five_le`, `LaurentSeries.laiSprangExp_zmod3`,
  `LaurentSeries.laiSprangExp_zmod5`, `LaurentSeries.laiSprangExp_zmod7`,
  `LaurentSeries.laiSprangExp_of_card_eq_nine`.
- `\label{eq:parameter-space}`, `\label{eq:visible-blocks}`: `LaurentSeries.LaiSprangParams`,
  `LaurentSeries.natCard_quadNonresidues_arrow_units`,
  `LaurentSeries.card_quadNonresidues_arrow_units`, `LaurentSeries.laiSprangTerm`,
  `LaurentSeries.laiSprangBlock`, `LaurentSeries.laiSprangSeries`, `LaurentSeries.laiSprangFamily`,
  `LaurentSeries.coeff_laiSprangSeries_dyadic`,
  `LaurentSeries.laiSprangParams_eq_of_dyadic_coeff_eq`, `LaurentSeries.laiSprangSeries_injective`,
  `LaurentSeries.laiSprangParams_eq_of_mem_tAdicCylinder`,
  `LaurentSeries.dist_laiSprangSeries_le_of_eq_lt`, `LaurentSeries.laiSprangParamShift`,
  `LaurentSeries.series_laiSprangSeries_eq_substSq_add`.
- `\label{un_contrex_lemma_tadic}`,
  `\label{eq:key-violation}`: `LaurentSeries.no_key_violation_laiSprangSeries`,
  `LaurentSeries.zpow_neg_two_mul_card_sub_one_le_laiSprangSeries`,
  `LaurentSeries.zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries`.

## Formalization Notes
None.
-/

@[expose] public section
open scoped LaurentSeries Polynomial
namespace LaurentSeries

/-! ### Quadratic non-residues $Z$, branch count $B$, and critical exponent $A_q$ -/

/-- Half the unit-group order $d = (q - 1) / 2$ of a finite type `Fq`. -/
def halfCardSubOne (Fq : Type*) [Fintype Fq] : ℕ := (Fintype.card Fq - 1) / 2
lemma halfCardSubOne_def (Fq : Type*) [Fintype Fq] :
    halfCardSubOne Fq = (Fintype.card Fq - 1) / 2 := rfl
/-- The finset $Z = \{\zeta \in \mathbb{F}_q^\times : \zeta^{(q - 1)/2} = -1\}$ of Euler
non-residues in `Fqˣ`. -/
noncomputable def quadNonresidues (Fq : Type*) [Field Fq] [Fintype Fq] : Finset Fqˣ := by
  classical exact Finset.univ.filter fun ζ : Fqˣ ↦ (ζ : Fq) ^ halfCardSubOne Fq = -1
lemma quadNonresidues_def (Fq : Type*) [Field Fq] [Fintype Fq] :
    quadNonresidues Fq = @Finset.filter Fqˣ (fun ζ : Fqˣ ↦ (ζ : Fq) ^ halfCardSubOne Fq = -1)
      (Classical.decPred _) (@Finset.univ Fqˣ (by classical infer_instance)) := rfl
/-- The dyadic scale branching count $B = (q - 1)^d$ with $d = (q - 1) / 2$. -/
def laiSprangBranchCount (Fq : Type*) [Fintype Fq] : ℕ :=
  (Fintype.card Fq - 1) ^ halfCardSubOne Fq
lemma laiSprangBranchCount_def (Fq : Type*) [Fintype Fq] :
    laiSprangBranchCount Fq = (Fintype.card Fq - 1) ^ halfCardSubOne Fq := rfl
/-- The critical logarithmic Hausdorff exponent $A_q = \frac{q - 1}{2} \log_2(q - 1)$. -/
noncomputable def laiSprangExp (Fq : Type*) [Fintype Fq] : ℝ :=
  ((Fintype.card Fq : ℝ) - 1) / 2 * Real.logb 2 ((Fintype.card Fq : ℝ) - 1)
lemma laiSprangExp_def (Fq : Type*) [Fintype Fq] : laiSprangExp Fq =
    ((Fintype.card Fq : ℝ) - 1) / 2 * Real.logb 2 ((Fintype.card Fq : ℝ) - 1) := rfl

section CardOnlyArithmetic
variable {Fq : Type*} [Fintype Fq]
/-- When `#Fq` is odd, $2 d = q - 1$. -/
theorem two_mul_halfCardSubOne (hodd : Odd (Fintype.card Fq)) :
    2 * halfCardSubOne Fq = Fintype.card Fq - 1 := by
  obtain ⟨k, hk⟩ := hodd; rw [halfCardSubOne_def, hk]; omega
/-- For any finite type with `#Fq ≥ 5`, the critical exponent satisfies $1 < A_q$. -/
theorem one_lt_laiSprangExp_of_five_le (h : 5 ≤ Fintype.card Fq) : 1 < laiSprangExp Fq := by
  have h4 : (4 : ℝ) ≤ (Fintype.card Fq : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast h
    linarith
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h4
  rw [hlog4] at hle; rw [laiSprangExp_def]; nlinarith
/-- When `#Fq = 9`, the critical exponent equals $A_9 = 12$. -/
theorem laiSprangExp_of_card_eq_nine (h : Fintype.card Fq = 9) : laiSprangExp Fq = 12 := by
  rw [laiSprangExp_def, h]; push_cast
  rw [show (9 : ℝ) - 1 = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; norm_num
end CardOnlyArithmetic

section QuadNonresiduesAndExp
variable {Fq : Type*} [Field Fq] [Fintype Fq]
@[simp, grind =] theorem mem_quadNonresidues_iff {ζ : Fqˣ} :
    ζ ∈ quadNonresidues Fq ↔ (ζ : Fq) ^ halfCardSubOne Fq = -1 := by
  classical
  change ζ ∈ Finset.univ.filter (fun η : Fqˣ ↦ (η : Fq) ^ halfCardSubOne Fq = -1) ↔ _; simp
/-- Every finite field of odd cardinality has at least $3$ elements. -/
theorem three_le_card_of_odd (hodd : Odd (Fintype.card Fq)) : 3 ≤ Fintype.card Fq := by
  have := Fintype.one_lt_card (α := Fq); obtain ⟨k, hk⟩ := hodd; omega
/-- In a finite field of odd cardinality, $d = (q - 1) / 2 \ge 1$. -/
theorem one_le_halfCardSubOne (hodd : Odd (Fintype.card Fq)) : 1 ≤ halfCardSubOne Fq := by
  have := three_le_card_of_odd hodd; rw [halfCardSubOne_def]; omega
private lemma ringChar_ne_two_of_odd (hodd : Odd (Fintype.card Fq)) : ringChar Fq ≠ 2 := by
  intro hchar; have := FiniteField.even_card_of_char_two hchar; obtain ⟨k, hk⟩ := hodd; omega
/-- In a finite field of odd cardinality, $(2 : \mathbb{F}_q) \neq 0$. -/
theorem two_ne_zero_of_odd (hodd : Odd (Fintype.card Fq)) : (2 : Fq) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_odd hodd)
/-- Euler's criterion in `Fq`: when `#Fq` is odd, a unit belongs to `quadNonresidues Fq` iff it
is not a square in `Fq`. -/
theorem mem_quadNonresidues_iff_not_isSquare (hodd : Odd (Fintype.card Fq)) {ζ : Fqˣ} :
    ζ ∈ quadNonresidues Fq ↔ ¬ IsSquare (ζ : Fq) := by
  have hchar := ringChar_ne_two_of_odd hodd
  have hdiv : Fintype.card Fq / 2 = halfCardSubOne Fq := by
    obtain ⟨k, hk⟩ := hodd; rw [halfCardSubOne_def, hk]; omega
  rw [mem_quadNonresidues_iff, FiniteField.isSquare_iff hchar ζ.ne_zero, hdiv]
  have hdich := FiniteField.pow_dichotomy hchar ζ.ne_zero; rw [hdiv] at hdich
  have hne1 : (-1 : Fq) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  rcases hdich with h1 | hm1 <;> simp [*, hne1.symm]
private lemma splits_and_roots_X_pow_halfCardSubOne_add_one (hodd : Odd (Fintype.card Fq)) :
    (Polynomial.X ^ halfCardSubOne Fq + 1 : Fq[X]).Splits ∧
      (Polynomial.X ^ halfCardSubOne Fq + 1 : Fq[X]).roots =
        (quadNonresidues Fq).val.map Units.val := by
  classical
  set d := halfCardSubOne Fq; have hd1 : 1 ≤ d := one_le_halfCardSubOne hodd
  have h2d : 2 * d = Fintype.card Fq - 1 := two_mul_halfCardSubOne hodd
  have hq3 : 3 ≤ Fintype.card Fq := three_le_card_of_odd hodd
  have hdvd_all : (Polynomial.X ^ d + 1 : Fq[X]) ∣ Polynomial.X ^ Fintype.card Fq - Polynomial.X :=
    (show (Polynomial.X ^ d + 1 : Fq[X]) ∣ Polynomial.X ^ (Fintype.card Fq - 1) - 1 from
      ⟨Polynomial.X ^ d - 1, by rw [← h2d, mul_comm 2, pow_mul]; ring⟩).trans
      ⟨Polynomial.X, by rw [sub_mul, ← pow_succ,
        show Fintype.card Fq - 1 + 1 = Fintype.card Fq by omega, one_mul]⟩
  have hne_all : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Fq[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (by omega)
  have hroots_all : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Fq[X]).roots =
      Finset.univ.val := FiniteField.roots_X_pow_card_sub_X Fq
  have hsplits_all : (Polynomial.X ^ Fintype.card Fq - Polynomial.X : Fq[X]).Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots_all,
      show (Finset.univ.val : Multiset Fq).card = Finset.univ.card from rfl,
      Finset.card_univ, Polynomial.natDegree_X_pow_sub_X (by omega)]
  have hmonic : (Polynomial.X ^ d + 1 : Fq[X]).Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hnodup : (Polynomial.X ^ d + 1 : Fq[X]).roots.Nodup :=
    Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hne_all hdvd_all)
      (hroots_all ▸ Finset.univ.nodup)
  refine ⟨hsplits_all.of_dvd hne_all hdvd_all,
    (Multiset.Nodup.ext hnodup ((quadNonresidues Fq).nodup.map Units.val_injective)).mpr fun x ↦ ?_⟩
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Multiset.mem_map]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hxpow : x ^ d = -1 := eq_neg_of_add_eq_zero_left hx
    have hx0 : x ≠ 0 := fun h0 ↦ one_ne_zero <| by
      rw [h0, zero_pow (by omega)] at hxpow; exact neg_eq_zero.mp hxpow.symm
    exact ⟨Units.mk0 x hx0, by rwa [Finset.mem_val, mem_quadNonresidues_iff, Units.val_mk0],
      Units.val_mk0 hx0⟩
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Finset.mem_val] at hζ; rw [mem_quadNonresidues_iff.mp hζ, neg_add_cancel]
/-- For odd `#Fq`, the set $Z$ of quadratic non-residues has cardinality $d = (q - 1)/2$. -/
theorem card_quadNonresidues (hodd : Odd (Fintype.card Fq)) :
    (quadNonresidues Fq).card = halfCardSubOne Fq := by
  obtain ⟨hsplits, hroots⟩ := splits_and_roots_X_pow_halfCardSubOne_add_one (Fq := Fq) hodd
  have hcard := Polynomial.splits_iff_card_roots.mp hsplits
  rw [hroots, Multiset.card_map, show (Polynomial.X ^ halfCardSubOne Fq + 1 : Fq[X]).natDegree =
    halfCardSubOne Fq by simp] at hcard; exact hcard
/-- For odd `#Fq`, `quadNonresidues Fq` is nonempty. -/
theorem nonempty_quadNonresidues (hodd : Odd (Fintype.card Fq)) :
    (quadNonresidues Fq).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have hcard := card_quadNonresidues hodd; have hd1 := one_le_halfCardSubOne hodd
  rw [hemp, Finset.card_empty] at hcard; omega
/-- Polynomial factorization $\prod_{\zeta \in Z} (X - \zeta) = X^{(q - 1)/2} + 1$ over `Fq` of
odd cardinality. -/
theorem prod_X_sub_C_quadNonresidues (hodd : Odd (Fintype.card Fq)) :
    ∏ ζ ∈ quadNonresidues Fq, (Polynomial.X - Polynomial.C ((ζ : Fqˣ) : Fq)) =
      Polynomial.X ^ halfCardSubOne Fq + 1 := by
  obtain ⟨hsplits, hroots⟩ := splits_and_roots_X_pow_halfCardSubOne_add_one (Fq := Fq) hodd
  have hd1 := one_le_halfCardSubOne hodd
  have heq := hsplits.eq_prod_roots_of_monic (Polynomial.monic_X_pow_add_C 1 (by omega))
  rw [hroots, Multiset.map_map] at heq; exact heq.symm
/-- For odd `#Fq`, $A_q = \log_2 B$ with $B = (q - 1)^d$. -/
theorem laiSprangExp_eq_logb_branchCount (hodd : Odd (Fintype.card Fq)) :
    laiSprangExp Fq = Real.logb 2 (laiSprangBranchCount Fq) := by
  have hq3 := three_le_card_of_odd hodd; have h2d := two_mul_halfCardSubOne hodd
  have hsub : ((Fintype.card Fq - 1 : ℕ) : ℝ) = (Fintype.card Fq : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card Fq), Nat.cast_one]
  have hd : ((Fintype.card Fq : ℝ) - 1) / 2 = (halfCardSubOne Fq : ℝ) := by
    rw [← hsub, ← h2d]; push_cast; ring
  rw [laiSprangExp_def, laiSprangBranchCount_def, Nat.cast_pow, hsub, Real.logb_pow, hd]
/-- For odd `#Fq`, $2^{A_q} = B$. -/
theorem two_rpow_laiSprangExp (hodd : Odd (Fintype.card Fq)) :
    (2 : ℝ) ^ laiSprangExp Fq = (laiSprangBranchCount Fq : ℝ) := by
  have hq3 := three_le_card_of_odd hodd
  have hB_pos : (0 : ℝ) < (laiSprangBranchCount Fq : ℝ) := by
    rw [laiSprangBranchCount_def]; exact_mod_cast pow_pos (by omega : 0 < Fintype.card Fq - 1) _
  rw [laiSprangExp_eq_logb_branchCount hodd, Real.rpow_logb (by norm_num) (by norm_num) hB_pos]
/-- For odd `#Fq`, $1 \le A_q$. -/
theorem one_le_laiSprangExp (hodd : Odd (Fintype.card Fq)) : 1 ≤ laiSprangExp Fq := by
  have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast three_le_card_of_odd hodd
    linarith
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
  rw [Real.logb_self_eq_one (by norm_num)] at hle; rw [laiSprangExp_def]; nlinarith
end QuadNonresiduesAndExp
section ConcreteExponents
/-- Over $\mathbb{F}_3$, the critical exponent equals $A_3 = 1$. -/
theorem laiSprangExp_zmod3 : laiSprangExp (ZMod 3) = 1 := by
  rw [laiSprangExp_def, ZMod.card 3]; push_cast
  rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]; norm_num
/-- Over $\mathbb{F}_5$, the critical exponent equals $A_5 = 4$. -/
theorem laiSprangExp_zmod5 : laiSprangExp (ZMod 5) = 4 := by
  rw [laiSprangExp_def, ZMod.card 5]; push_cast
  rw [show (5 : ℝ) - 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; norm_num
/-- Over $\mathbb{F}_7$, the critical exponent equals $A_7 = 3 \log_2 6$. -/
theorem laiSprangExp_zmod7 : laiSprangExp (ZMod 7) = 3 * Real.logb 2 6 := by
  rw [laiSprangExp_def, ZMod.card 7]; push_cast; norm_num
end ConcreteExponents

/-! ### Parametrized series $\Lambda_{\mathbf{a}}$, family $\mathcal{C}_q$, and dyadic structure -/

/-- Parameter space $\mathbf{a} = (a_{k,\zeta})_{k \ge 0,\, \zeta \in Z}$ with values in `Fqˣ`. -/
abbrev LaiSprangParams (Fq : Type*) [Field Fq] [Fintype Fq] := ℕ → quadNonresidues Fq → Fqˣ
/-- At each dyadic scale $k$, the parameter slice `quadNonresidues Fq → Fqˣ` has `Nat.card` equal
to $B = (q - 1)^d$ when `#Fq` is odd. -/
theorem natCard_quadNonresidues_arrow_units {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    Nat.card (quadNonresidues Fq → Fqˣ) = laiSprangBranchCount Fq := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units, Fintype.card_coe,
    card_quadNonresidues hodd, laiSprangBranchCount_def]
/-- At each dyadic scale $k$, `Fintype.card (quadNonresidues Fq → Fqˣ)` equals $B = (q - 1)^d$
when `#Fq` is odd. -/
theorem card_quadNonresidues_arrow_units {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) :
    Fintype.card (quadNonresidues Fq → Fqˣ) = laiSprangBranchCount Fq := by
  rw [← Nat.card_eq_fintype_card, natCard_quadNonresidues_arrow_units hodd]

section TermHelpers
variable {Fq : Type*} [Field Fq]
private noncomputable def toInf (k : Type*) [Field k] : k[X] →+* LaurentSeries k :=
  (RatFunc.toLaurentInf k).toRingHom.comp (algebraMap k[X] (RatFunc k))
private lemma toInf_apply {k : Type*} [Field k] (P : k[X]) :
    toInf k P = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) P) := rfl
private lemma toInf_X : toInf Fq Polynomial.X = HahnSeries.single (-1) 1 := by
  rw [toInf_apply, RatFunc.algebraMap_X, RatFunc.toLaurentInf_X]
private lemma substSq_toInf (P : Fq[X]) :
    substSqRingHom Fq (toInf Fq P) = toInf Fq (Polynomial.expand Fq 2 P) :=
  substSqRingHom_toLaurentInf_poly P
private lemma coeff_toInf_mul_eq_zero_of_le (P : Fq[X]) {S : LaurentSeries Fq} {B : ℤ}
    (hS : ∀ i : ℤ, i ≤ B → S.coeff i = 0) {i : ℤ} (hi : i ≤ B - (P.natDegree : ℤ)) :
    (toInf Fq P * S).coeff i = 0 := by
  rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal] at hkl; have hP : (toInf Fq P).coeff kl.1 ≠ 0 := hkl.1
  rw [toInf_apply, RatFunc.coeff_toLaurentInf_poly] at hP
  have hkl1 : kl.1 ≤ 0 := by by_contra hlt; exact hP (ite_eq_right hlt)
  have := Polynomial.le_natDegree_of_ne_zero (by rwa [ite_eq_left hkl1] at hP)
  rw [hS kl.2 (by omega), mul_zero]
private lemma evenPartPoly_and_oddPartPoly_of_decomp {Q Q₀ Q₁ : Fq[X]}
    (h : Q = Polynomial.expand Fq 2 Q₀ + Polynomial.X * Polynomial.expand Fq 2 Q₁) :
    evenPartPoly Q = Q₀ ∧ oddPartPoly Q = Q₁ := by
  refine ⟨?_, ?_⟩
  · ext j
    have hX0 : (Polynomial.X * Polynomial.expand Fq 2 Q₁).coeff (2 * j) = 0 := by
      rcases j with _ | j
      · simp
      · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Polynomial.coeff_X_mul,
          Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right (by omega)]
    rw [coeff_evenPartPoly, h, Polynomial.coeff_add,
      Polynomial.coeff_expand_mul' (by decide : 0 < 2), hX0, add_zero]
  · ext j; rw [coeff_oddPartPoly, h, Polynomial.coeff_add,
      Polynomial.coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
private lemma ratFunc_denom_term_eq (m : ℕ) (ζ : Fq) : (RatFunc.X : RatFunc Fq) ^ m - RatFunc.C ζ =
    algebraMap Fq[X] (RatFunc Fq) (Polynomial.X ^ m - Polynomial.C ζ) := by
  rw [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
private lemma poly_X_pow_sub_C_monic {m : ℕ} (hm : 1 ≤ m) (ζ : Fq) :
    (Polynomial.X ^ m - Polynomial.C ζ).Monic := by
  simpa [sub_eq_add_neg] using Polynomial.monic_X_pow_add_C (-ζ) (by omega)
private lemma poly_X_pow_sub_C_natDegree {m : ℕ} (hm : 1 ≤ m) (ζ : Fq) :
    (Polynomial.X ^ m - Polynomial.C ζ).natDegree = m := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hm),
    Polynomial.natDegree_X_pow]
private lemma toInf_X_pow_sub_C_ne_zero {m : ℕ} (hm : 1 ≤ m) (ζ : Fq) :
    toInf Fq (Polynomial.X ^ m - Polynomial.C ζ) ≠ 0 := by
  rw [toInf_apply]; exact (map_ne_zero_iff _ (RatFunc.toLaurentInf_injective Fq)).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr
      (poly_X_pow_sub_C_monic hm ζ).ne_zero)
private lemma infDeg_ratFunc_laiSprangTerm (k : ℕ) (ζ : Fq) :
    infDeg (RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k) /
      ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C ζ))) = -(2 ^ k : ℤ) ∧
    RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k) /
      ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C ζ)) ≠ 0 := by
  have hm : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hnum_eq : (RatFunc.X : RatFunc Fq) ^ (2 ^ k) =
      algebraMap Fq[X] (RatFunc Fq) (Polynomial.X ^ 2 ^ k) := by rw [map_pow, RatFunc.algebraMap_X]
  have hnum_ne : RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k)) ≠ 0 := by
    rw [RatFunc.toLaurentInf_X_pow]; exact HahnSeries.single_ne_zero one_ne_zero
  have hden_ne : RatFunc.toLaurentInf Fq
      ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C ζ) ≠ 0 := by
    rw [ratFunc_denom_term_eq, ← toInf_apply]; exact toInf_X_pow_sub_C_ne_zero hm ζ
  rw [map_div₀]; refine ⟨?_, div_ne_zero hnum_ne hden_ne⟩
  rw [infDeg_div hnum_ne hden_ne, hnum_eq, ratFunc_denom_term_eq, infDeg_toLaurentInf_poly,
    infDeg_toLaurentInf_poly, Polynomial.natDegree_X_pow, poly_X_pow_sub_C_natDegree hm ζ,
    pow_succ]; push_cast; ring
end TermHelpers
/-- The elementary Lai–Sprang rational series $\frac{t^{2^k}}{t^{2^{k+1}} - \zeta} \in \mathbb{I}_q$
at dyadic scale `k` and unit `ζ : Fqˣ`. -/
noncomputable def laiSprangTerm (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) (ζ : Fqˣ) :
    TAdicUnitBall Fq where
  series := RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k) /
    ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C (ζ : Fq)))
  coeff_eq_zero_of_le_zero n hn := by
    obtain ⟨hdeg, hne⟩ := infDeg_ratFunc_laiSprangTerm k (ζ : Fq)
    have hpos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
    exact (infDeg_le_iff_forall_coeff_eq_zero hne).mp hdeg.le n (by omega)
lemma laiSprangTerm_def (Fq : Type*) [Field Fq] [Fintype Fq] (k : ℕ) (ζ : Fqˣ) :
    (laiSprangTerm Fq k ζ).series = RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k) /
      ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C (ζ : Fq))) := rfl
/-- The $k$-th dyadic block $\sum_{\zeta \in Z} a_{k,\zeta} \frac{t^{2^k}}{t^{2^{k+1}} - \zeta}$. -/
noncomputable def laiSprangBlock (Fq : Type*) [Field Fq] [Fintype Fq]
    (a : LaiSprangParams Fq) (k : ℕ) : TAdicUnitBall Fq :=
  ∑ ζ : quadNonresidues Fq, ((a k ζ : Fqˣ) : Fq) • laiSprangTerm Fq k ζ.1
lemma laiSprangBlock_def (Fq : Type*) [Field Fq] [Fintype Fq] (a : LaiSprangParams Fq) (k : ℕ) :
    laiSprangBlock Fq a k =
      ∑ ζ : quadNonresidues Fq, ((a k ζ : Fqˣ) : Fq) • laiSprangTerm Fq k ζ.1 := rfl
/-- The Lai–Sprang parametrized series $\Lambda_{\mathbf{a}}(t) \in \mathbb{I}_q$. -/
noncomputable def laiSprangSeries (Fq : Type*) [Field Fq] [Fintype Fq]
    (a : LaiSprangParams Fq) : TAdicUnitBall Fq := ∑' k : ℕ, laiSprangBlock Fq a k
lemma laiSprangSeries_def (Fq : Type*) [Field Fq] [Fintype Fq] (a : LaiSprangParams Fq) :
    laiSprangSeries Fq a = ∑' k : ℕ, laiSprangBlock Fq a k := rfl
/-- The Lai–Sprang family $\mathcal{C}_q = \{\Lambda_{\mathbf{a}} : \mathbf{a}\}$. -/
noncomputable def laiSprangFamily (Fq : Type*) [Field Fq] [Fintype Fq] : Set (TAdicUnitBall Fq) :=
  Set.range (laiSprangSeries Fq)
lemma laiSprangFamily_def (Fq : Type*) [Field Fq] [Fintype Fq] :
    laiSprangFamily Fq = Set.range (laiSprangSeries Fq) := rfl
/-- Left shift $\sigma \mathbf{a} = (a_{k+1,\zeta})_{k \ge 0,\, \zeta \in Z}$. -/
def laiSprangParamShift {Fq : Type*} [Field Fq] [Fintype Fq]
    (a : LaiSprangParams Fq) : LaiSprangParams Fq := fun k ↦ a (k + 1)
lemma laiSprangParamShift_def {Fq : Type*} [Field Fq] [Fintype Fq] (a : LaiSprangParams Fq) :
    laiSprangParamShift a = fun k ↦ a (k + 1) := rfl
section LaiSprangSeriesAPI
variable {Fq : Type*} [Field Fq] [Fintype Fq]
private lemma one_lt_card_real : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
  exact_mod_cast Fintype.one_lt_card
private lemma zero_lt_card_real : (0 : ℝ) < (Fintype.card Fq : ℝ) :=
  zero_lt_one.trans one_lt_card_real
private lemma zero_le_card_real : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) := zero_lt_card_real.le
/-- Underlying Laurent series of `laiSprangTerm Fq k ζ`. -/
@[grind =] theorem series_laiSprangTerm (k : ℕ) (ζ : Fqˣ) :
    (laiSprangTerm Fq k ζ).series = RatFunc.toLaurentInf Fq ((RatFunc.X : RatFunc Fq) ^ (2 ^ k) /
      ((RatFunc.X : RatFunc Fq) ^ (2 ^ (k + 1)) - RatFunc.C (ζ : Fq))) := rfl
private lemma dyadic_mul_inj {j₁ k₁ j₂ k₂ : ℕ} :
    (2 * j₁ + 1) * 2 ^ k₁ = (2 * j₂ + 1) * 2 ^ k₂ ↔ j₁ = j₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hk⟩ ↦ by rw [hj, hk]⟩
  wlog hle : k₁ ≤ k₂ generalizing j₁ k₁ j₂ k₂
  · obtain ⟨hj, hk⟩ := this h.symm (by omega); exact ⟨hj.symm, hk.symm⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨by have hc := Nat.mul_right_cancel (by positivity) h; omega, rfl⟩
  · exfalso; set r := 2 ^ (k₂ - k₁ - 1)
    have hpow : 2 ^ k₂ = 2 ^ k₁ * (2 * r) := by
      rw [mul_comm 2, ← pow_succ, show k₂ - k₁ - 1 + 1 = k₂ - k₁ by omega, ← pow_add,
        show k₁ + (k₂ - k₁) = k₂ by omega]
    have hmul : (2 * j₁ + 1) * 2 ^ k₁ = (2 * ((2 * j₂ + 1) * r)) * 2 ^ k₁ := by
      calc (2 * j₁ + 1) * 2 ^ k₁ = (2 * j₂ + 1) * (2 ^ k₁ * (2 * r)) := by rw [← hpow, h]
        _ = (2 * ((2 * j₂ + 1) * r)) * 2 ^ k₁ := by ring
    have hc := Nat.mul_right_cancel (by positivity) hmul; omega
private noncomputable def poleTerm (ζ : Fqˣ) : LaurentSeries Fq :=
  ((tAdicCoeffEquiv Fq).symm fun j : ℕ ↦ (ζ : Fq) ^ j).series
private lemma coeff_poleTerm_of_le_zero (ζ : Fqˣ) {n : ℤ} (hn : n ≤ 0) :
    (poleTerm ζ).coeff n = 0 := by
  rw [poleTerm, coeff_series_tAdicCoeffEquiv_symm, ite_eq_right (by omega)]
private lemma coeff_poleTerm_pos (ζ : Fqˣ) (j : ℕ) :
    (poleTerm ζ).coeff ((j : ℤ) + 1) = (ζ : Fq) ^ j := by
  rw [poleTerm, coeff_series_tAdicCoeffEquiv_symm, ite_eq_left (by omega),
    show ((j : ℤ) + 1 - 1).toNat = j by omega]
private lemma toInf_X_sub_C_mul_poleTerm (ζ : Fqˣ) :
    toInf Fq (Polynomial.X - Polynomial.C (ζ : Fq)) * poleTerm ζ = 1 := by
  rw [map_sub, toInf_X, toInf_apply, RatFunc.algebraMap_C, RatFunc.toLaurentInf_C, sub_mul,
    HahnSeries.C_apply]; ext n
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    sub_neg_eq_add, sub_zero, one_mul, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_right hn.ne, coeff_poleTerm_of_le_zero ζ (by omega),
      coeff_poleTerm_of_le_zero ζ hn.le, mul_zero, sub_zero]
  · simpa [coeff_poleTerm_of_le_zero ζ le_rfl] using coeff_poleTerm_pos ζ 0
  · set j := (n - 1).toNat
    rw [ite_eq_right hn.ne', show n + 1 = ((j + 1 : ℕ) : ℤ) + 1 by omega,
      coeff_poleTerm_pos ζ (j + 1), show n = (j : ℤ) + 1 by omega, coeff_poleTerm_pos ζ j,
      pow_succ', sub_self]
private lemma denom_mul_series_laiSprangTerm (k : ℕ) (ζ : Fqˣ) :
    toInf Fq (Polynomial.X ^ (2 ^ (k + 1)) - Polynomial.C (ζ : Fq)) *
      (laiSprangTerm Fq k ζ).series = HahnSeries.single (-(2 ^ k : ℤ)) 1 := by
  have hne := toInf_X_pow_sub_C_ne_zero (Nat.one_le_pow (k + 1) 2 (by decide)) (ζ : Fq)
  rw [series_laiSprangTerm, map_div₀, ratFunc_denom_term_eq, ← toInf_apply, mul_div_cancel₀ _ hne,
    RatFunc.toLaurentInf_X_pow]; push_cast; rfl
private lemma series_laiSprangTerm_zero (ζ : Fqˣ) :
    (laiSprangTerm Fq 0 ζ).series = HahnSeries.single (-1) 1 * substSqRingHom Fq (poleTerm ζ) := by
  refine mul_left_cancel₀ (toInf_X_pow_sub_C_ne_zero (m := 2 ^ (0 + 1)) (by decide) (ζ : Fq))
    ((denom_mul_series_laiSprangTerm 0 ζ).trans ?_)
  rw [pow_zero, show Polynomial.X ^ (2 ^ (0 + 1)) - Polynomial.C (ζ : Fq) =
      Polynomial.expand Fq 2 (Polynomial.X - Polynomial.C (ζ : Fq)) by simp,
    ← substSq_toInf, mul_left_comm, ← map_mul, toInf_X_sub_C_mul_poleTerm,
    map_one (substSqRingHom Fq), mul_one]
private lemma substSqRingHom_series_laiSprangTerm (k : ℕ) (ζ : Fqˣ) :
    substSqRingHom Fq (laiSprangTerm Fq k ζ).series = (laiSprangTerm Fq (k + 1) ζ).series := by
  refine mul_left_cancel₀
    (toInf_X_pow_sub_C_ne_zero (Nat.one_le_pow (k + 2) 2 (by decide)) (ζ : Fq)) ?_
  have hmap := congrArg (substSqRingHom Fq) (denom_mul_series_laiSprangTerm k ζ)
  rw [map_mul, substSq_toInf, map_sub, map_pow, Polynomial.expand_X, Polynomial.expand_C, ← pow_mul,
    show 2 * 2 ^ (k + 1) = 2 ^ (k + 2) by rw [pow_succ _ (k + 1)]; ring, substSqRingHom_single,
    show 2 * -(2 ^ k : ℤ) = -(2 ^ (k + 1) : ℤ) by rw [pow_succ]; ring] at hmap
  exact hmap.trans (denom_mul_series_laiSprangTerm (k + 1) ζ).symm
/-- Dyadic coefficient formula for `laiSprangTerm`: $[t^{-(2j + 1)2^k}] = \zeta^j$. -/
@[grind =] theorem coeff_laiSprangTerm_dyadic (k j : ℕ) (ζ : Fqˣ) :
    (laiSprangTerm Fq k ζ).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) = (ζ : Fq) ^ j := by
  induction k with
  | zero =>
    rw [series_laiSprangTerm_zero, HahnSeries.coeff_single_mul, sub_neg_eq_add, one_mul, pow_zero,
      mul_one, show ((2 * j + 1 : ℕ) : ℤ) + 1 = 2 * ((j : ℤ) + 1) by push_cast; ring,
      substSqRingHom_coeff_two_mul, coeff_poleTerm_pos]
  | succ k ih =>
    rw [← substSqRingHom_series_laiSprangTerm,
      show (((2 * j + 1) * 2 ^ (k + 1) : ℕ) : ℤ) = 2 * (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) by
        rw [pow_succ]; push_cast; ring, substSqRingHom_coeff_two_mul, ih]
/-- Outside $(2j + 1)2^k$, all Laurent coefficients of `laiSprangTerm Fq k ζ` vanish. -/
theorem coeff_laiSprangTerm_of_forall_ne (k : ℕ) (ζ : Fqˣ) {n : ℤ}
    (hn : ∀ j : ℕ, n ≠ (((2 * j + 1) * 2 ^ k : ℕ) : ℤ)) :
    (laiSprangTerm Fq k ζ).series.coeff n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [series_laiSprangTerm_zero, HahnSeries.coeff_single_mul, sub_neg_eq_add, one_mul]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact substSqRingHom_coeff_of_not_even _ fun j ↦ by omega
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, substSqRingHom_coeff_two_mul]
      refine coeff_poleTerm_of_le_zero ζ ?_; by_contra hlt; refine hn m.toNat ?_
      have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [pow_zero, mul_one]; push_cast; omega
  | succ k ih =>
    rw [← substSqRingHom_series_laiSprangTerm]; rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, substSqRingHom_coeff_two_mul]
      exact ih fun j hj ↦ hn j (by rw [hj, pow_succ]; push_cast; ring)
    · exact substSqRingHom_coeff_of_not_even _ fun j ↦ by omega
/-- Every summand `laiSprangTerm Fq k ζ` has exact ultrametric norm $q^{-2^k}$. -/
@[simp, grind =] theorem norm_laiSprangTerm (k : ℕ) (ζ : Fqˣ) :
    ‖laiSprangTerm Fq k ζ‖ = (Fintype.card Fq : ℝ) ^ (-(2 ^ k : ℤ)) := by
  obtain ⟨hdeg, hne⟩ := infDeg_ratFunc_laiSprangTerm k (ζ : Fq)
  rw [norm_tAdicUnitBall_def, series_laiSprangTerm, infNorm_of_ne_zero _ hne, hdeg]
/-- Ultrametric bound `‖laiSprangBlock Fq a k‖ ≤ q^{-2^k}` on the $k$-th dyadic block. -/
theorem norm_laiSprangBlock_le (a : LaiSprangParams Fq) (k : ℕ) :
    ‖laiSprangBlock Fq a k‖ ≤ (Fintype.card Fq : ℝ) ^ (-(2 ^ k : ℤ)) := by
  rw [norm_tAdicUnitBall_def, infNorm_le_zpow_iff_forall_coeff_eq_zero one_lt_card_real]
  intro n hn; rw [neg_neg] at hn; rw [laiSprangBlock_def, series_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ζ _ ↦ ?_
  rw [series_smul, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_laiSprangTerm_of_forall_ne k ζ.1 (fun j ↦ ?_), mul_zero]
  have hnat : 2 ^ k ≤ (2 * j + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have : (2 ^ k : ℤ) ≤ (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) := by exact_mod_cast hnat
  omega
/-- Unconditional summability of `laiSprangBlock Fq a` in `TAdicUnitBall Fq`. -/
theorem summable_laiSprangBlock (a : LaiSprangParams Fq) : Summable (laiSprangBlock Fq a) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ((Fintype.card Fq : ℝ)⁻¹) ^ k)
    (summable_geometric_of_lt_one (inv_nonneg.mpr zero_le_card_real)
      (inv_lt_one_of_one_lt₀ one_lt_card_real)) fun k ↦ (norm_laiSprangBlock_le a k).trans ?_
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have : (k : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast k.lt_two_pow_self
  exact (zpow_le_zpow_iff_right₀ one_lt_card_real).mpr (by omega)
@[simp, grind =] theorem mem_laiSprangFamily_iff {Θ : TAdicUnitBall Fq} :
    Θ ∈ laiSprangFamily Fq ↔ ∃ a : LaiSprangParams Fq, laiSprangSeries Fq a = Θ := Iff.rfl
@[simp, grind =] theorem laiSprangParamShift_apply (a : LaiSprangParams Fq) (k : ℕ) :
    laiSprangParamShift a k = a (k + 1) := rfl
private lemma coeff_laiSprangSeries_eq_sum_range (a : LaiSprangParams Fq) {n : ℤ} {N : ℕ}
    (hN : n < (2 ^ N : ℤ)) : (laiSprangSeries Fq a).series.coeff n =
      ∑ k ∈ Finset.range N, (laiSprangBlock Fq a k).series.coeff n := by
  rw [laiSprangSeries_def, (summable_laiSprangBlock a).hasSum.tsum_eq]
  refine hasSum_coeff_tAdicUnitBall (summable_laiSprangBlock a).hasSum n (N := N) fun k hk ↦
    (norm_laiSprangBlock_le a k).trans_lt <| (zpow_lt_zpow_iff_right₀ one_lt_card_real).mpr <| by
      have hpow : (2 ^ N : ℤ) ≤ (2 ^ k : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk
      omega
private lemma coeff_laiSprangBlock_dyadic (a : LaiSprangParams Fq) (k j : ℕ) :
    (laiSprangBlock Fq a k).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) =
      ∑ ζ : quadNonresidues Fq, ((a k ζ : Fqˣ) : Fq) * (ζ.1 : Fq) ^ j := by
  rw [laiSprangBlock_def, series_sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun ζ _ ↦ by
    rw [series_smul, HahnSeries.coeff_smul, smul_eq_mul, coeff_laiSprangTerm_dyadic]
private lemma coeff_laiSprangBlock_of_ne_scale (a : LaiSprangParams Fq) {m k j : ℕ} (hmk : m ≠ k) :
    (laiSprangBlock Fq a m).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) = 0 := by
  rw [laiSprangBlock_def, series_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ζ _ ↦ ?_
  rw [series_smul, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_laiSprangTerm_of_forall_ne m ζ.1 (fun j' h ↦ ?_), mul_zero]
  exact hmk (dyadic_mul_inj.mp (by exact_mod_cast h)).2.symm
/-- Dyadic Laurent coefficient formula: the coefficient of $t^{-(2j + 1)2^k}$ in
$\Lambda_{\mathbf{a}}$ equals $\sum_{\zeta \in Z} a_{k,\zeta} \zeta^j$. -/
@[grind =] theorem coeff_laiSprangSeries_dyadic (a : LaiSprangParams Fq) (k j : ℕ) :
    (laiSprangSeries Fq a).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) =
      ∑ ζ : quadNonresidues Fq, ((a k ζ : Fqˣ) : Fq) * (ζ.1 : Fq) ^ j := by
  set M := (2 * j + 1) * 2 ^ k
  have hkM : k < M + 1 := by
    have hk2 : k < 2 ^ k := k.lt_two_pow_self
    have h2M : 1 * 2 ^ k ≤ (2 * j + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : (M : ℤ) < (2 ^ (M + 1) : ℤ) := by
    exact_mod_cast Nat.lt_trans (Nat.lt_succ_self M) (M + 1).lt_two_pow_self
  rw [coeff_laiSprangSeries_eq_sum_range a hlt,
    Finset.sum_eq_single k (fun m _ hmk ↦ coeff_laiSprangBlock_of_ne_scale a hmk)
      (fun hk ↦ absurd (Finset.mem_range.mpr hkM) hk), coeff_laiSprangBlock_dyadic]
private lemma eq_zero_of_sum_quadNonresidues_mul_pow_eq_zero (hodd : Odd (Fintype.card Fq))
    {v : quadNonresidues Fq → Fq}
    (hv : ∀ j < halfCardSubOne Fq, ∑ ζ : quadNonresidues Fq, v ζ * (ζ.1 : Fq) ^ j = 0) : v = 0 := by
  have hcard : Fintype.card (quadNonresidues Fq) = halfCardSubOne Fq := by
    rw [Fintype.card_coe, card_quadNonresidues hodd]
  let e : Fin (halfCardSubOne Fq) ≃ quadNonresidues Fq := (Fintype.equivFinOfCardEq hcard).symm
  have hf_inj : Function.Injective (fun i : Fin (halfCardSubOne Fq) ↦ ((e i).1 : Fq)) :=
    Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hve := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj fun j : Fin _ ↦ by
    rw [Equiv.sum_comp e fun ζ ↦ v ζ * (ζ.1 : Fq) ^ (j : ℕ)]; exact hv j.1 j.isLt
  funext ζ; simpa using congrFun hve (e.symm ζ)
/-- Vandermonde parameter determination at dyadic scale `k`: if `#Fq` is odd and the coefficients
of $t^{-(2j+1)2^k}$ in $\Lambda_{\mathbf{a}_1}$ and $\Lambda_{\mathbf{a}_2}$ agree for all
$j < d$, then $a_1(k) = a_2(k)$. -/
theorem laiSprangParams_eq_of_dyadic_coeff_eq (hodd : Odd (Fintype.card Fq))
    {a₁ a₂ : LaiSprangParams Fq} {k : ℕ}
    (h : ∀ j < halfCardSubOne Fq,
      (laiSprangSeries Fq a₁).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ) =
        (laiSprangSeries Fq a₂).series.coeff (((2 * j + 1) * 2 ^ k : ℕ) : ℤ)) : a₁ k = a₂ k := by
  have hzero := eq_zero_of_sum_quadNonresidues_mul_pow_eq_zero hodd
    (v := fun ζ ↦ ((a₁ k ζ : Fqˣ) : Fq) - ((a₂ k ζ : Fqˣ) : Fq)) fun j hj ↦ by
      have hj' := h j hj
      rw [coeff_laiSprangSeries_dyadic, coeff_laiSprangSeries_dyadic, ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at hj'; simpa only [sub_mul] using hj'
  funext ζ; exact Units.ext (sub_eq_zero.mp (congrFun hzero ζ))
/-- For odd `#Fq`, the parametrization `laiSprangSeries Fq` is injective. -/
theorem laiSprangSeries_injective (hodd : Odd (Fintype.card Fq)) :
    Function.Injective (laiSprangSeries Fq) := fun _ _ h ↦
  funext fun _ ↦ laiSprangParams_eq_of_dyadic_coeff_eq hodd fun _ _ ↦ by rw [h]
/-- Cylinder parameter determination: if `#Fq` is odd and both $\Lambda_{\mathbf{a}_1}$ and
$\Lambda_{\mathbf{a}_2}$ lie in a length-$N$ cylinder `tAdicCylinder Fq w`, then $a_1(k) = a_2(k)$
for every dyadic scale $k$ with $(q - 2) 2^k \le N$. -/
theorem laiSprangParams_eq_of_mem_tAdicCylinder (hodd : Odd (Fintype.card Fq)) {N : ℕ}
    {w : Fin N → Fq} {a₁ a₂ : LaiSprangParams Fq}
    (h₁ : laiSprangSeries Fq a₁ ∈ tAdicCylinder Fq w)
    (h₂ : laiSprangSeries Fq a₂ ∈ tAdicCylinder Fq w) {k : ℕ}
    (hk : (Fintype.card Fq - 2) * 2 ^ k ≤ N) : a₁ k = a₂ k := by
  have h2d := two_mul_halfCardSubOne hodd; have hq3 := three_le_card_of_odd hodd
  refine laiSprangParams_eq_of_dyadic_coeff_eq hodd fun j hj ↦ ?_
  set m := (2 * j + 1) * 2 ^ k
  have hm_pos : 1 ≤ m := Nat.mul_pos (by omega) (by positivity)
  have hm_le : m ≤ N := (Nat.mul_le_mul_right (2 ^ k) (by omega)).trans hk
  have hcoord := congrFun ((mem_tAdicCylinder_iff.mp h₁).trans (mem_tAdicCylinder_iff.mp h₂).symm)
    ⟨m - 1, by omega⟩
  rw [infTailCoords_apply, infTailCoords_apply] at hcoord
  simpa [show ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) by omega] using hcoord
/-- Ultrametric tail diameter bound: if $\mathbf{a}_1$ and $\mathbf{a}_2$ agree on all scales
$k < K$, then $\mathrm{dist}(\Lambda_{\mathbf{a}_1}, \Lambda_{\mathbf{a}_2}) \le q^{-2^K}$. -/
theorem dist_laiSprangSeries_le_of_eq_lt {a₁ a₂ : LaiSprangParams Fq} {K : ℕ}
    (h : ∀ k < K, a₁ k = a₂ k) : dist (laiSprangSeries Fq a₁) (laiSprangSeries Fq a₂) ≤
      (Fintype.card Fq : ℝ) ^ (-(2 ^ K : ℤ)) := by
  rw [dist_tAdicUnitBall_def, infNorm_le_zpow_iff_forall_coeff_eq_zero one_lt_card_real]
  intro n hn; rw [neg_neg] at hn
  rw [HahnSeries.coeff_sub, sub_eq_zero, coeff_laiSprangSeries_eq_sum_range a₁ hn,
    coeff_laiSprangSeries_eq_sum_range a₂ hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [laiSprangBlock_def, laiSprangBlock_def, h k (Finset.mem_range.mp hk)]
private lemma substSqRingHom_series_laiSprangBlock (a : LaiSprangParams Fq) (k : ℕ) :
    substSqRingHom Fq (laiSprangBlock Fq (laiSprangParamShift a) k).series =
      (laiSprangBlock Fq a (k + 1)).series := by
  rw [laiSprangBlock_def, laiSprangBlock_def, series_sum, series_sum, map_sum]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [series_smul, series_smul, laiSprangParamShift_apply, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul, map_mul, HahnSeries.C_apply, substSqRingHom_single, mul_zero,
    substSqRingHom_series_laiSprangTerm]
/-- Parametrized squaring functional equation:
$\Lambda_{\mathbf{a}}(t) = \Lambda_{\sigma\mathbf{a}}(t^2) + \sum_{\zeta \in Z} a_{0,\zeta}
\frac{t}{t^2 - \zeta}$. -/
theorem series_laiSprangSeries_eq_substSq_add (a : LaiSprangParams Fq) :
    (laiSprangSeries Fq a).series =
      substSqRingHom Fq (laiSprangSeries Fq (laiSprangParamShift a)).series +
        (laiSprangBlock Fq a 0).series := by
  ext n; set N := n.toNat + 1
  have hn_lt : n < (2 ^ (N + 1) : ℤ) := by
    have : ((N + 1 : ℕ) : ℤ) < (2 ^ (N + 1) : ℤ) := by exact_mod_cast (N + 1).lt_two_pow_self
    omega
  rw [HahnSeries.coeff_add, coeff_laiSprangSeries_eq_sum_range a hn_lt, Finset.sum_range_succ']
  congr 1; rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, substSqRingHom_coeff_two_mul]
    have hm_lt : m < (2 ^ N : ℤ) := by
      have : (N : ℤ) < (2 ^ N : ℤ) := by exact_mod_cast N.lt_two_pow_self
      omega
    rw [coeff_laiSprangSeries_eq_sum_range (laiSprangParamShift a) hm_lt]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← substSqRingHom_series_laiSprangBlock, substSqRingHom_coeff_two_mul]
  · rw [substSqRingHom_coeff_of_not_even _ (fun j ↦ by omega)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [← substSqRingHom_series_laiSprangBlock,
        substSqRingHom_coeff_of_not_even _ (fun j ↦ by omega)]
private lemma infFracPart_toInf_mul_poleTerm (H : Fq[X]) (ζ : Fqˣ) :
    infFracPart Fq (toInf Fq H * poleTerm ζ) = H.eval (ζ : Fq) • poleTerm ζ := by
  obtain ⟨B, hB⟩ := Polynomial.dvd_iff_isRoot.mpr (show (H - Polynomial.C (H.eval (ζ : Fq))).IsRoot
    (ζ : Fq) by rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_self])
  have hmul : toInf Fq H * poleTerm ζ = toInf Fq B + H.eval (ζ : Fq) • poleTerm ζ := by
    conv_lhs => rw [show H = B * (Polynomial.X - Polynomial.C (ζ : Fq)) +
      Polynomial.C (H.eval (ζ : Fq)) by linear_combination hB]
    rw [map_add, map_mul, add_mul, mul_assoc, toInf_X_sub_C_mul_poleTerm, mul_one,
      toInf_apply (Polynomial.C _), RatFunc.algebraMap_C, RatFunc.toLaurentInf_C,
      HahnSeries.C_mul_eq_smul]
  exact (infPolyPart_eq_and_infFracPart_eq_of_eq_add hmul fun n hn ↦ by
    rw [HahnSeries.coeff_smul, coeff_poleTerm_of_le_zero ζ hn, smul_zero]).2
private noncomputable def zeroBlockPole (a : LaiSprangParams Fq) : LaurentSeries Fq :=
  ∑ ζ : quadNonresidues Fq, ((a 0 ζ : Fqˣ) : Fq) • poleTerm ζ.1
private lemma series_laiSprangBlock_zero (a : LaiSprangParams Fq) :
    (laiSprangBlock Fq a 0).series =
      HahnSeries.single (-1) 1 * substSqRingHom Fq (zeroBlockPole a) := by
  rw [laiSprangBlock_def, series_sum, zeroBlockPole, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [series_smul, series_laiSprangTerm_zero, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul, map_mul, HahnSeries.C_apply, substSqRingHom_single, mul_zero]; ring
private lemma infFracPart_toInf_mul_zeroBlockPole (a : LaiSprangParams Fq) (H : Fq[X]) :
    infFracPart Fq (toInf Fq H * zeroBlockPole a) =
      ∑ ζ : quadNonresidues Fq, (((a 0 ζ : Fqˣ) : Fq) * H.eval (ζ.1 : Fq)) • poleTerm ζ.1 := by
  rw [zeroBlockPole, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun ζ _ ↦ by
    rw [mul_smul_comm, map_smul, infFracPart_toInf_mul_poleTerm, smul_smul]
private lemma key_violation_iff_coeff_eq_zero {Q : Fq[X]} (hQ : Q ≠ 0) (W : LaurentSeries Fq) :
    infNorm (Fintype.card Fq : ℝ) (toInf Fq Q) *
        infNorm (Fintype.card Fq : ℝ) (infFracPart Fq W) < 1 ↔
      ∀ j : ℤ, j ≤ (Q.natDegree : ℤ) → (infFracPart Fq W).coeff j = 0 := by
  set q := (Fintype.card Fq : ℝ); set R := infFracPart Fq W
  have hq1 : 1 < q := one_lt_card_real; have hq0 : 0 < q := zero_lt_card_real
  rw [toInf_apply, infNorm_toLaurentInf_poly q hQ, ← zpow_natCast]
  refine ⟨fun hlt j hj ↦ ?_, fun hvan ↦ ?_⟩
  · by_contra hne
    have hR0 : R ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hord : R.order ≤ j := HahnSeries.order_le_of_coeff_ne_zero hne
    refine hlt.not_ge ?_
    rw [infNorm_of_ne_zero q hR0, ← zpow_add₀ hq0.ne', ← zpow_zero q]
    exact (zpow_le_zpow_iff_right₀ hq1).mpr (by rw [infDeg_def]; omega)
  · have hle : infNorm q R ≤ q ^ (-(Q.natDegree : ℤ) - 1) := by
      rw [infNorm_le_zpow_iff_forall_coeff_eq_zero hq1]; exact fun n hn ↦ hvan n (by omega)
    calc q ^ (Q.natDegree : ℤ) * infNorm q R
        ≤ q ^ (Q.natDegree : ℤ) * q ^ (-(Q.natDegree : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left hle (zpow_nonneg hq0.le _)
      _ = q ^ (-1 : ℤ) := by rw [← zpow_add₀ hq0.ne']; congr 1; omega
      _ < 1 := by rw [← zpow_zero q]; exact (zpow_lt_zpow_iff_right₀ hq1).mpr (by omega)
private lemma laiSprang_split_core (a : LaiSprangParams Fq) {P A B U : Fq[X]}
    {R : LaurentSeries Fq}
    (hSplit : toInf Fq P = substSqRingHom Fq (toInf Fq A) +
      HahnSeries.single (-1) 1 * substSqRingHom Fq (toInf Fq B))
    (hEq : toInf Fq P * (laiSprangSeries Fq a).series = toInf Fq U + R) :
    (toInf Fq A * (laiSprangSeries Fq (laiSprangParamShift a)).series +
      toInf Fq (B * Polynomial.X) * zeroBlockPole a =
      toInf Fq (evenPartPoly U) + evenPartLaurent R) ∧
    (toInf Fq B * (laiSprangSeries Fq (laiSprangParamShift a)).series +
      toInf Fq A * zeroBlockPole a =
      toInf Fq (oddPartPoly U) + oddPartLaurent R) := by
  have hsq : (HahnSeries.single (-1) (1 : Fq) : LaurentSeries Fq) * HahnSeries.single (-1) 1 =
      substSqRingHom Fq (toInf Fq Polynomial.X) := by
    rw [toInf_X, substSqRingHom_single, HahnSeries.single_mul_single, mul_one]; congr 1
  have hU : toInf Fq U = substSqRingHom Fq (toInf Fq (evenPartPoly U)) +
      HahnSeries.single (-1) 1 * substSqRingHom Fq (toInf Fq (oddPartPoly U)) := by
    conv_lhs => rw [eq_expandTwo_evenPart_add_X_mul_oddPart U]
    rw [map_add, map_mul, toInf_X, ← substSq_toInf, ← substSq_toInf]
  have hL : toInf Fq P * (laiSprangSeries Fq a).series =
      substSqRingHom Fq (toInf Fq A * (laiSprangSeries Fq (laiSprangParamShift a)).series +
        toInf Fq (B * Polynomial.X) * zeroBlockPole a) +
      HahnSeries.single (-1) 1 * substSqRingHom Fq
        (toInf Fq B * (laiSprangSeries Fq (laiSprangParamShift a)).series +
          toInf Fq A * zeroBlockPole a) := by
    rw [hSplit, series_laiSprangSeries_eq_substSq_add a, series_laiSprangBlock_zero]
    trans substSqRingHom Fq (toInf Fq A) *
          substSqRingHom Fq (laiSprangSeries Fq (laiSprangParamShift a)).series +
        (HahnSeries.single (-1) 1 * HahnSeries.single (-1) 1) *
          (substSqRingHom Fq (toInf Fq B) * substSqRingHom Fq (zeroBlockPole a)) +
        HahnSeries.single (-1) 1 *
          (substSqRingHom Fq (toInf Fq B) *
            substSqRingHom Fq (laiSprangSeries Fq (laiSprangParamShift a)).series +
            substSqRingHom Fq (toInf Fq A) * substSqRingHom Fq (zeroBlockPole a))
    · ring
    · rw [hsq]; simp only [map_add, map_mul]; ring
  have hEq' := hL.symm.trans (hEq.trans (by rw [hU]))
  have hE := congrArg evenPartLaurent hEq'; have hO := congrArg oddPartLaurent hEq'
  simp only [evenPartLaurent_add, evenPartLaurent_substSq, evenPartLaurent_single_neg_one_mul,
    oddPartLaurent_substSq, mul_zero, add_zero, oddPartLaurent_add,
    oddPartLaurent_single_neg_one_mul, zero_add] at hE hO
  exact ⟨hE, hO⟩
private lemma eval_zero_of_cancel_vandermonde (hodd : Odd (Fintype.card Fq))
    (a : LaiSprangParams Fq) {A B U C D : Fq[X]} {R : LaurentSeries Fq} {s ε : ℕ}
    (hE : toInf Fq A * (laiSprangSeries Fq (laiSprangParamShift a)).series +
      toInf Fq (B * Polynomial.X) * zeroBlockPole a =
      toInf Fq (evenPartPoly U) + evenPartLaurent R)
    (hO : toInf Fq B * (laiSprangSeries Fq (laiSprangParamShift a)).series +
      toInf Fq A * zeroBlockPole a =
      toInf Fq (oddPartPoly U) + oddPartLaurent R)
    (hCA : C * A = D * B)
    (hR0 : ∀ i : ℤ, i ≤ (s : ℤ) → (evenPartLaurent R).coeff i = 0)
    (hR1 : ∀ i : ℤ, i ≤ (s : ℤ) + (ε : ℤ) → (oddPartLaurent R).coeff i = 0)
    (hCdeg : (C.natDegree : ℤ) ≤ (s : ℤ) - (halfCardSubOne Fq : ℤ))
    (hDdeg : (D.natDegree : ℤ) ≤ (s : ℤ) + (ε : ℤ) - (halfCardSubOne Fq : ℤ)) :
    ∀ ζ : quadNonresidues Fq, (C * (B * Polynomial.X) - D * A).eval (ζ.1 : Fq) = 0 := by
  set H := C * (B * Polynomial.X) - D * A; set P' := C * evenPartPoly U - D * oddPartPoly U
  set Δ := toInf Fq C * evenPartLaurent R - toInf Fq D * oddPartLaurent R
  have hsub := congrArg₂ (· - ·) (congrArg (toInf Fq C * ·) hE) (congrArg (toInf Fq D * ·) hO)
  have hH_eq : toInf Fq H * zeroBlockPole a = toInf Fq P' + Δ := by
    have hkill : toInf Fq C * (toInf Fq A * (laiSprangSeries Fq (laiSprangParamShift a)).series) -
        toInf Fq D * (toInf Fq B * (laiSprangSeries Fq (laiSprangParamShift a)).series) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hCA, sub_self]
    dsimp only [H, P', Δ] at *; simp only [map_sub, map_mul] at hsub hkill ⊢
    linear_combination hsub - hkill
  have hΔ_vanish : ∀ i : ℤ, i ≤ (halfCardSubOne Fq : ℤ) → Δ.coeff i = 0 := fun i hi ↦ by
    rw [HahnSeries.coeff_sub, coeff_toInf_mul_eq_zero_of_le C hR0 (by omega),
      coeff_toInf_mul_eq_zero_of_le D hR1 (by omega), sub_zero]
  have hfrac := congrArg (infFracPart Fq) hH_eq
  rw [map_add, toInf_apply P', infFracPart_toLaurentInf_poly, zero_add,
    infFracPart_toInf_mul_zeroBlockPole] at hfrac
  have hzero := eq_zero_of_sum_quadNonresidues_mul_pow_eq_zero hodd
    (v := fun ζ ↦ ((a 0 ζ : Fqˣ) : Fq) * H.eval (ζ.1 : Fq)) fun j hj ↦ by
      have hc := congrArg (fun x : LaurentSeries Fq ↦ x.coeff ((j : ℤ) + 1)) hfrac
      rw [HahnSeries.coeff_sum, coeff_infFracPart, ite_eq_left (by omega),
        hΔ_vanish ((j : ℤ) + 1) (by omega)] at hc
      simpa only [HahnSeries.coeff_smul, smul_eq_mul, coeff_poleTerm_pos] using hc
  exact fun ζ ↦ (mul_eq_zero.mp (congrFun hzero ζ)).resolve_left (a 0 ζ).ne_zero
private lemma vanish_of_split_eq (a : LaiSprangParams Fq) {A G V : Fq[X]} {E : LaurentSeries Fq}
    {s : ℕ} (hEq : toInf Fq A * (laiSprangSeries Fq (laiSprangParamShift a)).series +
      toInf Fq G * zeroBlockPole a = toInf Fq V + E)
    (hG : ∀ ζ : quadNonresidues Fq, G.eval (ζ.1 : Fq) = 0)
    (hE : ∀ j : ℤ, j ≤ (s : ℤ) → E.coeff j = 0) :
    ∀ j : ℤ, j ≤ (s : ℤ) → (infFracPart Fq (toInf Fq A *
      (laiSprangSeries Fq (laiSprangParamShift a)).series)).coeff j = 0 := fun j hj ↦ by
  have hf := congrArg (fun x ↦ (infFracPart Fq x).coeff j) hEq
  rw [map_add, map_add, toInf_apply V, infFracPart_toLaurentInf_poly, zero_add,
    infFracPart_toInf_mul_zeroBlockPole,
    Finset.sum_eq_zero (fun ζ _ ↦ by rw [hG ζ, mul_zero, zero_smul]), add_zero] at hf
  rw [hf, coeff_infFracPart]; split_ifs with h1 <;> [exact hE j hj; rfl]
private lemma exists_smaller_violation (hodd : Odd (Fintype.card Fq)) (a : LaiSprangParams Fq)
    (m : ℕ) {Q : Fq[X]} (hQ : Q ≠ 0) (hdvd : (Polynomial.X ^ (Fintype.card Fq - 1) - 1) ∣ Q)
    (hR : ∀ j : ℤ, j ≤ (Q.natDegree : ℤ) → (infFracPart Fq (toInf Fq (Q * Polynomial.X ^ m) *
      (laiSprangSeries Fq a).series)).coeff j = 0) :
    ∃ (m' : ℕ) (Q' : Fq[X]), Q' ≠ 0 ∧ Q'.natDegree < Q.natDegree ∧
      (Polynomial.X ^ (Fintype.card Fq - 1) - 1) ∣ Q' ∧ ∀ j : ℤ, j ≤ (Q'.natDegree : ℤ) →
        (infFracPart Fq (toInf Fq (Q' * Polynomial.X ^ m') *
          (laiSprangSeries Fq (laiSprangParamShift a)).series)).coeff j = 0 := by
  obtain ⟨Qt, hQt_eq⟩ := hdvd; have hQt_ne : Qt ≠ 0 := fun h0 ↦ hQ (by simp [hQt_eq, h0])
  set d := halfCardSubOne Fq; have hd1 : 1 ≤ d := one_le_halfCardSubOne hodd
  have h2d : 2 * d = Fintype.card Fq - 1 := two_mul_halfCardSubOne hodd
  have h2ne : (2 : Fq) ≠ 0 := two_ne_zero_of_odd hodd
  set D : Fq[X] := Polynomial.X ^ (Fintype.card Fq - 1) - 1
  have hD_monic : D.Monic := by simpa [D] using poly_X_pow_sub_C_monic (by omega) (1 : Fq)
  have hD_expand : Polynomial.expand Fq 2 (Polynomial.X ^ d - 1) = D := by
    dsimp only [D]; rw [← h2d, map_sub, map_pow, map_one, Polynomial.expand_X, ← pow_mul, mul_comm]
  set Qt₀ := evenPartPoly Qt; set Qt₁ := oddPartPoly Qt
  set Q₀ := (Polynomial.X ^ d - 1) * Qt₀; set Q₁ := (Polynomial.X ^ d - 1) * Qt₁
  set s := Q.natDegree / 2; set ε := Q.natDegree % 2
  have hQ_decomp : Q = Polynomial.expand Fq 2 Q₀ + Polynomial.X * Polynomial.expand Fq 2 Q₁ := by
    rw [hQt_eq, eq_expandTwo_evenPart_add_X_mul_oddPart Qt, map_mul, map_mul, hD_expand]; ring
  have hdeg_sum : Q.natDegree = 2 * d + Qt.natDegree := by
    rw [hQt_eq, Polynomial.natDegree_mul hD_monic.ne_zero hQt_ne]
    simpa [D, h2d] using poly_X_pow_sub_C_natDegree (m := 2 * d) (by omega) (1 : Fq)
  have hs_def : Q.natDegree = 2 * s + ε ∧ ε < 2 ∧ d ≤ s := ⟨by omega, by omega, by omega⟩
  have hQt₀_deg : (Qt₀.natDegree : ℤ) ≤ (s : ℤ) - (d : ℤ) := by
    have : 2 * Qt₀.natDegree ≤ Qt.natDegree := two_mul_natDegree_evenPartPoly_le Qt; omega
  have hQt₁_deg : (Qt₁.natDegree : ℤ) ≤ (s : ℤ) - (d : ℤ) := by
    by_cases h1 : Qt₁ = 0
    · rw [h1, Polynomial.natDegree_zero]; omega
    · have : 2 * Qt₁.natDegree + 1 ≤ Qt.natDegree := two_mul_natDegree_oddPartPoly_add_one_le h1
      omega
  have hXQt₁_deg : ((Polynomial.X * Qt₁).natDegree : ℤ) ≤ (s : ℤ) + (ε : ℤ) - (d : ℤ) := by
    by_cases h1 : Qt₁ = 0
    · rw [h1, mul_zero, Polynomial.natDegree_zero]; omega
    · have : 2 * Qt₁.natDegree + 1 ≤ Qt.natDegree := two_mul_natDegree_oddPartPoly_add_one_le h1
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h1, Polynomial.natDegree_X]; omega
  set W := toInf Fq (Q * Polynomial.X ^ m) * (laiSprangSeries Fq a).series
  have hW_eq := (toLaurentInf_infPolyPart_add_infFracPart W).symm
  have hR0 : ∀ i : ℤ, i ≤ (s : ℤ) → (evenPartLaurent (infFracPart Fq W)).coeff i = 0 := fun i hi ↦
    evenPartLaurent_coeff_eq_zero_of_le (L := (Q.natDegree : ℤ)) hR (by omega)
  have hR1 : ∀ i : ℤ, i ≤ (s : ℤ) + (ε : ℤ) → (oddPartLaurent (infFracPart Fq W)).coeff i = 0 :=
    fun i hi ↦ oddPartLaurent_coeff_eq_zero_of_le (L := (Q.natDegree : ℤ)) hR (by omega)
  have hQi_eval : ∀ ζ : quadNonresidues Fq, Q₀.eval (ζ.1 : Fq) = -2 * Qt₀.eval (ζ.1 : Fq) ∧
      Q₁.eval (ζ.1 : Fq) = -2 * Qt₁.eval (ζ.1 : Fq) := fun ζ ↦ by
    have hζd : (ζ.1 : Fq) ^ d = -1 := mem_quadNonresidues_iff.mp ζ.2
    constructor <;> (simp only [Q₀, Q₁, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hζd]; ring)
  have hsq_imp_zero : ∀ ζ : quadNonresidues Fq, ∀ c : Fq, c ≠ 0 →
      c * (Qt₀.eval (ζ.1 : Fq) ^ 2 - (ζ.1 : Fq) * Qt₁.eval (ζ.1 : Fq) ^ 2) = 0 →
      Qt₀.eval (ζ.1 : Fq) = 0 ∧ Qt₁.eval (ζ.1 : Fq) = 0 := fun ζ c hc hmul ↦ by
    have hsq := (mul_eq_zero.mp hmul).resolve_left hc
    have h1_0 : Qt₁.eval (ζ.1 : Fq) = 0 := by
      by_contra h1_ne; refine (mem_quadNonresidues_iff_not_isSquare hodd).mp ζ.2
        ⟨Qt₀.eval (ζ.1 : Fq) / Qt₁.eval (ζ.1 : Fq), ?_⟩
      have heq := sub_eq_zero.mp hsq; field_simp [h1_ne]; linear_combination -heq
    exact ⟨by rw [h1_0, zero_pow (by decide), mul_zero, sub_zero, pow_eq_zero_iff (by decide)]
      at hsq; exact hsq, h1_0⟩
  obtain ⟨hroots, m₀, m₁, hvan₀, hvan₁⟩ :
      (∀ ζ : quadNonresidues Fq, Qt₀.eval (ζ.1 : Fq) = 0 ∧ Qt₁.eval (ζ.1 : Fq) = 0) ∧
      ∃ m₀ m₁ : ℕ,
        (∀ j : ℤ, j ≤ (s : ℤ) → (infFracPart Fq (toInf Fq (Q₀ * Polynomial.X ^ m₀) *
          (laiSprangSeries Fq (laiSprangParamShift a)).series)).coeff j = 0) ∧
        (∀ j : ℤ, j ≤ (s : ℤ) → (infFracPart Fq (toInf Fq (Q₁ * Polynomial.X ^ m₁) *
          (laiSprangSeries Fq (laiSprangParamShift a)).series)).coeff j = 0) := by
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hSplit : toInf Fq (Q * Polynomial.X ^ (n + n)) =
          substSqRingHom Fq (toInf Fq (Q₀ * Polynomial.X ^ n)) +
            HahnSeries.single (-1) 1 * substSqRingHom Fq (toInf Fq (Q₁ * Polynomial.X ^ n)) := by
        rw [show n + n = 2 * n by omega, hQ_decomp]; simp only [map_mul, map_add, map_pow,
          substSq_toInf, Polynomial.expand_X, ← pow_mul, ← toInf_X]; ring
      obtain ⟨hE, hO⟩ := laiSprang_split_core a hSplit hW_eq
      have heval := eval_zero_of_cancel_vandermonde hodd a hE hO (C := Qt₁) (D := Qt₀)
        (by dsimp only [Q₀, Q₁]; ring) hR0 hR1 hQt₁_deg (by omega)
      have hroots : ∀ ζ : quadNonresidues Fq,
          Qt₀.eval (ζ.1 : Fq) = 0 ∧ Qt₁.eval (ζ.1 : Fq) = 0 := fun ζ ↦ by
        have hz := heval ζ; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, (hQi_eval ζ).1, (hQi_eval ζ).2] at hz
        exact hsq_imp_zero ζ ((2 : Fq) * (ζ.1 : Fq) ^ n)
          (mul_ne_zero h2ne (pow_ne_zero n ζ.1.ne_zero)) (by linear_combination hz)
      exact ⟨hroots, n, n,
        vanish_of_split_eq a hE (fun ζ ↦ by simp [(hQi_eval ζ).2, (hroots ζ).2]) hR0,
        vanish_of_split_eq a hO (fun ζ ↦ by simp [(hQi_eval ζ).1, (hroots ζ).1])
          fun j hj ↦ hR1 j (by omega)⟩
    · have hSplit : toInf Fq (Q * Polynomial.X ^ (2 * n + 1)) =
          substSqRingHom Fq (toInf Fq (Q₁ * Polynomial.X ^ (n + 1))) +
            HahnSeries.single (-1) 1 * substSqRingHom Fq (toInf Fq (Q₀ * Polynomial.X ^ n)) := by
        rw [hQ_decomp]; simp only [map_mul, map_add, map_pow, substSq_toInf, Polynomial.expand_X,
          pow_succ, pow_mul, ← toInf_X]; ring
      obtain ⟨hE, hO⟩ := laiSprang_split_core a hSplit hW_eq
      have heval := eval_zero_of_cancel_vandermonde hodd a hE hO (C := Qt₀)
        (D := Polynomial.X * Qt₁) (by dsimp only [Q₀, Q₁]; ring) hR0 hR1 hQt₀_deg hXQt₁_deg
      have hroots : ∀ ζ : quadNonresidues Fq,
          Qt₀.eval (ζ.1 : Fq) = 0 ∧ Qt₁.eval (ζ.1 : Fq) = 0 := fun ζ ↦ by
        have hz := heval ζ; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, (hQi_eval ζ).1, (hQi_eval ζ).2] at hz
        exact hsq_imp_zero ζ ((-2 : Fq) * (ζ.1 : Fq) ^ (n + 1))
          (mul_ne_zero (neg_ne_zero.mpr h2ne) (pow_ne_zero (n + 1) ζ.1.ne_zero))
          (by linear_combination hz)
      exact ⟨hroots, n, n + 1,
        vanish_of_split_eq a hO (fun ζ ↦ by simp [(hQi_eval ζ).2, (hroots ζ).2])
          fun j hj ↦ hR1 j (by omega),
        vanish_of_split_eq a hE (fun ζ ↦ by simp [(hQi_eval ζ).1, (hroots ζ).1]) hR0⟩
  obtain ⟨hQ₀_even, hQ₁_odd⟩ := evenPartPoly_and_oddPartPoly_of_decomp hQ_decomp
  have hdvd_of_roots (P : Fq[X]) (hP : ∀ ζ : quadNonresidues Fq, P.eval (ζ.1 : Fq) = 0) :
      D ∣ (Polynomial.X ^ d - 1) * P := by
    obtain ⟨K, hK⟩ : (Polynomial.X ^ d + 1 : Fq[X]) ∣ P := by
      rw [← prod_X_sub_C_quadNonresidues hodd]; exact Finset.prod_dvd_of_coprime
        ((Polynomial.pairwise_coprime_X_sub_C Units.val_injective).set_pairwise _)
        fun ζ hζ ↦ Polynomial.dvd_iff_isRoot.mpr (hP ⟨ζ, hζ⟩)
    exact ⟨K, by dsimp only [D]; rw [hK, ← h2d, mul_comm 2 d, pow_mul]; ring⟩
  rcases Nat.even_or_odd Q.natDegree with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hks : k = s := by omega
    have hQ₀_s : Q₀.coeff s ≠ 0 := by
      rw [← hQ₀_even, coeff_evenPartPoly, show 2 * s = k + k by omega, ← hk]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ₀_s (by simp [h0])
    have hQ₀_deg : Q₀.natDegree = s := le_antisymm
      (by have h2 := two_mul_natDegree_evenPartPoly_le Q; rw [hQ₀_even] at h2; omega)
      (Polynomial.le_natDegree_of_ne_zero hQ₀_s)
    exact ⟨m₀, Q₀, hQ₀_ne, by omega, hdvd_of_roots Qt₀ fun ζ ↦ (hroots ζ).1, hQ₀_deg.symm ▸ hvan₀⟩
  · have hks : k = s := by omega
    have hQ₁_s : Q₁.coeff s ≠ 0 := by
      rw [← hQ₁_odd, coeff_oddPartPoly, ← hks, ← hk]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ₁_s (by simp [h0])
    have hQ₁_deg : Q₁.natDegree = s := le_antisymm
      (by have h2 := two_mul_natDegree_oddPartPoly_add_one_le (hQ₁_odd ▸ hQ₁_ne)
          rw [hQ₁_odd] at h2; omega) (Polynomial.le_natDegree_of_ne_zero hQ₁_s)
    exact ⟨m₁, Q₁, hQ₁_ne, by omega, hdvd_of_roots Qt₁ fun ζ ↦ (hroots ζ).2, hQ₁_deg.symm ▸ hvan₁⟩
/-- Non-existence of key Diophantine violations: when `#Fq` is odd, no parameter choice
$\mathbf{a}$, exponent $m \ge 0$, and nonzero polynomial $Q \in \mathbb{F}_q[t]$ divisible by
$t^{q - 1} - 1$ can satisfy $|Q|\,|\langle Q t^m \Lambda_{\mathbf{a}}\rangle| < 1$. -/
theorem no_key_violation_laiSprangSeries (hodd : Odd (Fintype.card Fq)) (a : LaiSprangParams Fq)
    (m : ℕ) {Q : Fq[X]} (hQ : Q ≠ 0) (hdvd : (Polynomial.X ^ (Fintype.card Fq - 1) - 1) ∣ Q) :
    1 ≤ infNorm (Fintype.card Fq : ℝ)
          (RatFunc.toLaurentInf Fq (algebraMap Fq[X] (RatFunc Fq) Q)) *
        infNorm (Fintype.card Fq : ℝ) (infFracPart Fq (RatFunc.toLaurentInf Fq
          (algebraMap Fq[X] (RatFunc Fq) (Q * Polynomial.X ^ m)) *
            (laiSprangSeries Fq a).series)) := by
  suffices hmain : ∀ deg : ℕ, ∀ (a : LaiSprangParams Fq) (m : ℕ) (Q : Fq[X]),
      Q.natDegree = deg → Q ≠ 0 → (Polynomial.X ^ (Fintype.card Fq - 1) - 1) ∣ Q →
      ¬ (∀ j : ℤ, j ≤ (Q.natDegree : ℤ) → (infFracPart Fq (toInf Fq (Q * Polynomial.X ^ m) *
        (laiSprangSeries Fq a).series)).coeff j = 0) by
    by_contra hlt; push Not at hlt
    rw [← toInf_apply, ← toInf_apply, key_violation_iff_coeff_eq_zero hQ] at hlt
    exact hmain Q.natDegree a m Q rfl hQ hdvd hlt
  intro deg; induction deg using Nat.strong_induction_on with
  | _ deg ih =>
    intro a m Q hdeg hQ hdvd hR
    obtain ⟨m', Q', hQ', hlt, hdvd', hR'⟩ := exists_smaller_violation hodd a m hQ hdvd hR
    exact ih Q'.natDegree (hdeg ▸ hlt) (laiSprangParamShift a) m' Q' rfl hQ' hdvd' hR'
/-- Uniform $t$-adic mark lower bound $m_t(\Lambda_{\mathbf{a}}) \ge q^{-2(q - 1)}$ for every
parameter choice $\mathbf{a}$ over a finite field `Fq` of odd cardinality. -/
theorem zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries (hodd : Odd (Fintype.card Fq))
    (a : LaiSprangParams Fq) : (Fintype.card Fq : ℝ) ^ (-(2 * (Fintype.card Fq - 1) : ℤ)) ≤
      tAdicMark Fq (laiSprangSeries Fq a) := by
  rw [le_tAdicMark_iff_forall_poly_pow]; intro M hM m
  set q := (Fintype.card Fq : ℝ); have hq3 := three_le_card_of_odd hodd
  have hq1 : 1 < q := one_lt_card_real; have hq0 : 0 < q := zero_lt_card_real
  set D : Fq[X] := Polynomial.X ^ (Fintype.card Fq - 1) - 1
  have hD_monic : D.Monic := by simpa [D] using poly_X_pow_sub_C_monic (by omega) (1 : Fq)
  have hD_deg : D.natDegree = Fintype.card Fq - 1 := by
    simpa [D] using poly_X_pow_sub_C_natDegree (by omega) (1 : Fq)
  have h1 := no_key_violation_laiSprangSeries hodd a m (mul_ne_zero hD_monic.ne_zero hM) ⟨M, rfl⟩
  have hnorm_DM : infNorm q (toInf Fq (D * M)) =
      q ^ (Fintype.card Fq - 1) * infNorm q (toInf Fq M) := by
    rw [map_mul, infNorm_mul hq0.ne', toInf_apply, infNorm_toLaurentInf_poly q hD_monic.ne_zero,
      hD_deg]
  have hfrac_DM : infNorm q (infFracPart Fq (toInf Fq (D * M * Polynomial.X ^ m) *
        (laiSprangSeries Fq a).series)) ≤ q ^ (Fintype.card Fq - 1) * infNorm q (infFracPart Fq
        (toInf Fq (M * Polynomial.X ^ m) * (laiSprangSeries Fq a).series)) := by
    set W := toInf Fq (M * Polynomial.X ^ m) * (laiSprangSeries Fq a).series
    have hsplit : infFracPart Fq (toInf Fq (D * M * Polynomial.X ^ m) *
        (laiSprangSeries Fq a).series) = infFracPart Fq (toInf Fq D * infFracPart Fq W) := by
      have hw := toLaurentInf_infPolyPart_add_infFracPart W; rw [← toInf_apply] at hw
      rw [mul_assoc D M, map_mul (toInf Fq), mul_assoc]; change infFracPart Fq (toInf Fq D * W) = _
      conv_lhs => rw [← hw, mul_add, ← map_mul, map_add, toInf_apply,
        infFracPart_toLaurentInf_poly, zero_add]
    have hinf : infNorm q (infFracPart Fq (toInf Fq D * infFracPart Fq W)) ≤
        infNorm q (toInf Fq D * infFracPart Fq W) := by
      simpa using infNorm_infFracPart_le_sub_toLaurentInf_poly hq1
        (toInf Fq D * infFracPart Fq W) (0 : Fq[X])
    rw [hsplit]; exact hinf.trans_eq (by
      rw [infNorm_mul hq0.ne', toInf_apply, infNorm_toLaurentInf_poly q hD_monic.ne_zero, hD_deg])
  simp_rw [← toInf_apply] at h1 ⊢
  have hcomb : (1 : ℝ) ≤ q ^ ((2 * (Fintype.card Fq - 1) : ℕ) : ℤ) * (infNorm q (toInf Fq M) *
      infNorm q (infFracPart Fq (toInf Fq (M * Polynomial.X ^ m) *
        (laiSprangSeries Fq a).series))) := by
    refine h1.trans ?_; rw [hnorm_DM]
    refine (mul_le_mul_of_nonneg_left hfrac_DM
      (mul_nonneg (pow_nonneg hq0.le (Fintype.card Fq - 1))
        (infNorm_nonneg hq0.le (toInf Fq M)))).trans_eq ?_
    rw [zpow_natCast, two_mul, pow_add]; ring
  have hmul_zpow := mul_le_mul_of_nonneg_left hcomb
    (zpow_nonneg hq0.le (-(2 * (Fintype.card Fq - 1) : ℤ)))
  rwa [mul_one, ← mul_assoc, ← zpow_add₀ hq0.ne',
    show (-(2 * (Fintype.card Fq - 1) : ℤ)) + ((2 * (Fintype.card Fq - 1) : ℕ) : ℤ) = 0 by omega,
    zpow_zero, one_mul] at hmul_zpow

/-- **Uniform Counterexample Lemma**: when `#Fq` is odd, every $\Lambda_{\mathbf{a}}$ satisfies
$\inf_{0 \neq M \in \mathbb{F}_q[t],\, m \ge 0} |M|\,|\langle M t^m \Lambda_{\mathbf{a}}\rangle|
\ge q^{-2(q - 1)}$. -/
theorem zpow_neg_two_mul_card_sub_one_le_laiSprangSeries (hodd : Odd (Fintype.card Fq))
    (a : LaiSprangParams Fq) : (Fintype.card Fq : ℝ) ^ (-(2 * (Fintype.card Fq - 1) : ℤ)) ≤
      ⨅ (M : {f : Fq[X] // f ≠ 0}) (m : ℕ), infNorm (Fintype.card Fq : ℝ)
        (RatFunc.toLaurentInf Fq (algebraMap Fq[X] (RatFunc Fq) M.1)) *
      infNorm (Fintype.card Fq : ℝ) (infFracPart Fq (RatFunc.toLaurentInf Fq
        (algebraMap Fq[X] (RatFunc Fq) (M.1 * Polynomial.X ^ m)) *
          (laiSprangSeries Fq a).series)) := by
  rw [← tAdicMark_eq_iInf_poly_pow]
  exact zpow_neg_two_mul_card_sub_one_le_tAdicMark_laiSprangSeries hodd a
end LaiSprangSeriesAPI

end LaurentSeries
