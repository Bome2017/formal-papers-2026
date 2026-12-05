module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajesh P. Singh, Dinesh Kumar, Jitendra
   Prakash, "Inverses of six classes of permutation polynomials of the form
   $x+γ\mathrm{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic", arXiv:2601.02919,
   https://arxiv.org/abs/2601.02919. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2601_02919.InversesCubic
public import Papers.arxiv_2601_02919.InversesOdd
public import Papers.arxiv_2601_02919.PermutationCriteria

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Concrete `GaloisField` Instantiations and Boundary Counterexamples for `arxiv-2601.02919`

This module instantiates the main theorems of Singh, Kumar, and Prakash (`arXiv:2601.02919v2`) on
canonical `GaloisField` towers $\mathbb{F}_{2^{2m}} / \mathbb{F}_{2^m}$ (`m = 3`, `m = 2`, and
`m = 1`) under standard Lean axioms, verifying joint hypothesis satisfiability on non-degenerate
extensions where the permutation polynomials act non-trivially, and providing compiling
counterexamples on genuine finite-field carriers for all five statement discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2601_02919.galoisQuadExt` and `Papers.arxiv_2601_02919.galoisBaseField`:
  canonical quadratic finite-field extension $\mathbb{F}_{2^{2m}} / \mathbb{F}_{2^m}$ for `0 < m`.
* `Papers.arxiv_2601_02919.exists_nontrivial_base_inverses_m3`: joint instantiation of
  `permF1`..`permF4` and their inverses on $\mathbb{F}_{64} / \mathbb{F}_8$ (`m = 3`) for a
  parameter $\gamma \in \mathbb{F}_8 \setminus \mathbb{F}_2$ where `permF1` is non-identity.
* `Papers.arxiv_2601_02919.exists_subfieldFour_inverses_m3`: joint instantiation of trace-one
  and $\mathbb{F}_{2^2} \setminus \mathbb{F}_2$ inverses (`permF3`..`permF6` with `q = 8, t = 5`)
  on $\mathbb{F}_{64} / \mathbb{F}_8$, verifying non-identity action of `permF5` and `permF6`.
* `Papers.arxiv_2601_02919.exists_trace_one_notMem_subfieldFour_m3` and
  `Papers.arxiv_2601_02919.exists_even_degree_trace_one_nonperm_m2`: sharpness witnesses
  separating trace-one parameters outside $\mathbb{F}_{2^2}$ (`m = 3`) and even degree (`m = 2`),
  plus even-degree piecewise `invG3`/`invG4` instantiation on $\mathbb{F}_{16} / \mathbb{F}_4$.
* `Papers.arxiv_2601_02919.erratum_intro_thm5_m1_gamma_one`,
  `Papers.arxiv_2601_02919.erratum_intro_thm6_m1_gamma_one`,
  `Papers.arxiv_2601_02919.erratum_lem1_zero_beta_m3`,
  `Papers.arxiv_2601_02919.erratum_thm3_3_unparenthesized_trace_m3`, and
  `Papers.arxiv_2601_02919.erratum_zero_exp_m1`: compiling counterexamples for the five items in
  `README.md#formalization-notes`.

## Source correspondence

* `inverse-10-01-26.tex` (`arXiv:2601.02919v2`):
  * Section 1 (`Theorem 1.1`–`Theorem 1.6`, `inverse-10-01-26.tex:79-126`), Section 2
    (`Lemma 2.1`–`Lemma 2.4`, `inverse-10-01-26.tex:131-228`), and Section 3
    (`Theorem 3.1`–`Theorem 3.6`).
  * Also formalizes compiling finite-field counterexamples for `Theorem 1.5`
    (`inverse-10-01-26.tex:119-122`), `Theorem 1.6` (`inverse-10-01-26.tex:123-126`), `Lemma 2.2`
    (`inverse-10-01-26.tex:143-149`), `Theorem 3.3`, and the $m = 1, t = 0$ exponent-positivity
    boundary in `Lemma 2.1` and `Theorem 3.3`–`Theorem 3.6`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Canonical `GaloisField` Quadratic Tower $\mathbb{F}_{2^{2m}} / \mathbb{F}_{2^m}$ -/

/-- The finite field $\mathbb{F}_{2^{2m}}$ realized as Mathlib's `GaloisField 2 (2 * m)`. -/
abbrev galoisQuadExt (m : ℕ) : Type :=
  GaloisField 2 (2 * m)

/-- The canonical base subfield $\mathbb{F}_{2^m} \subseteq \mathbb{F}_{2^{2m}}$ realized via
`IntermediateField.frobeniusPow`. -/
noncomputable def galoisBaseField (m : ℕ) :
    IntermediateField (ZMod 2) (galoisQuadExt m) :=
  IntermediateField.frobeniusPow (ZMod 2) (galoisQuadExt m) m

theorem galoisBaseField_def (m : ℕ) :
    galoisBaseField m = IntermediateField.frobeniusPow (ZMod 2) (galoisQuadExt m) m := by
  rfl

/-- For `0 < m`, `galoisBaseField m` has cardinality `2 ^ m`. -/
theorem natCard_galoisBaseField {m : ℕ} (hm : 0 < m) :
    Nat.card (galoisBaseField m) = 2 ^ m := by
  have h2m : 2 * m ≠ 0 := by omega
  have hfin : Module.finrank (ZMod 2) (galoisQuadExt m) = 2 * m :=
    GaloisField.finrank 2 h2m
  have hdvd : m ∣ Module.finrank (ZMod 2) (galoisQuadExt m) := ⟨2, by rw [hfin, mul_comm]⟩
  rw [galoisBaseField_def, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- For `0 < m`, `galoisQuadExt m` has degree `2` over `galoisBaseField m`. -/
theorem finrank_galoisBaseField_galoisQuadExt {m : ℕ} (hm : 0 < m) :
    Module.finrank (galoisBaseField m) (galoisQuadExt m) = 2 := by
  have h2m : 2 * m ≠ 0 := by omega
  have hfin_tot : Module.finrank (ZMod 2) (galoisQuadExt m) = 2 * m :=
    GaloisField.finrank 2 h2m
  have hdvd : m ∣ Module.finrank (ZMod 2) (galoisQuadExt m) := ⟨2, by rw [hfin_tot, mul_comm]⟩
  have hfin_base : Module.finrank (ZMod 2) (galoisBaseField m) = m := by
    rw [galoisBaseField_def]
    exact IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hmul := Module.finrank_mul_finrank (ZMod 2) (galoisBaseField m) (galoisQuadExt m)
  rw [hfin_base, hfin_tot] at hmul
  exact Nat.eq_of_mul_eq_mul_left hm (hmul.trans (mul_comm 2 m))

/-- For `0 < m`, `galoisQuadExt m` has cardinality `(2 ^ m) ^ 2`. -/
theorem natCard_galoisQuadExt {m : ℕ} (hm : 0 < m) :
    Nat.card (galoisQuadExt m) = (2 ^ m) ^ 2 :=
  natCard_extension_eq_sq (natCard_galoisBaseField hm) (finrank_galoisBaseField_galoisQuadExt hm)

/-! ### 2. Non-Degenerate Intended-Domain Instantiations (`m = 3` and `m = 2`) -/

private theorem exists_notMem_zero_one_of_four_le_card {F : Type*} [Field F] [Finite F]
    (hcard : 4 ≤ Nat.card F) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have hfc : 4 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  have hex : ∃ c : F, c ∉ ({0, 1} : Finset F) := by
    by_contra! hall
    have hle : Fintype.card F ≤ 2 :=
      (Finset.card_le_card (s := Finset.univ) (fun c _ ↦ hall c)).trans Finset.card_le_two
    omega
  obtain ⟨c, hc⟩ := hex
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc⟩

/-- Joint intended-domain instantiation of the base-field inverse theorems on
$\mathbb{F}_{64} / \mathbb{F}_8$ (`m = 3`, $q = 8$) for a parameter
$\gamma \in \mathbb{F}_8 \setminus \mathbb{F}_2$, with `permF1 8 γ` acting non-trivially on
$\mathbb{F}_{64}$. -/
theorem exists_nontrivial_base_inverses_m3 :
    ∃ γ : galoisQuadExt 3,
      γ ∈ Set.range (algebraMap (galoisBaseField 3) (galoisQuadExt 3)) ∧
      γ ∉ (⊥ : Subfield (galoisQuadExt 3)) ∧
      IsCompositionalInverse (permF1 8 γ) (invG1 8 γ) ∧
      IsCompositionalInverse (permF2 8 γ) (invG2 8 γ) ∧
      IsCompositionalInverse (permF3 8 γ) (invG3Base 8 γ) ∧
      IsCompositionalInverse (permF4 8 γ) (invG4Base 8 γ) ∧
      ∃ x : galoisQuadExt 3, (permF1 8 γ).eval x ≠ x := by
  have hm : (0 : ℕ) < 3 := by decide
  have hK : Nat.card (galoisBaseField 3) = 2 ^ 3 := natCard_galoisBaseField hm
  have hfin : Module.finrank (galoisBaseField 3) (galoisQuadExt 3) = 2 :=
    finrank_galoisBaseField_galoisQuadExt hm
  have _ : Finite (galoisBaseField 3) := finite_of_natCard_eq_two_pow hK
  have _ : CharP (galoisBaseField 3) 2 := charP_two_of_natCard_eq_two_pow hK
  have _ : CharP (galoisQuadExt 3) 2 := charP_extension_two_of_natCard_eq_two_pow hK
  obtain ⟨c, hc0, hc1⟩ :=
    exists_notMem_zero_one_of_four_le_card (F := galoisBaseField 3) (by rw [hK]; norm_num)
  let γ : galoisQuadExt 3 := algebraMap (galoisBaseField 3) (galoisQuadExt 3) c
  have hγ_mem : γ ∈ Set.range (algebraMap (galoisBaseField 3) (galoisQuadExt 3)) := ⟨c, rfl⟩
  have hγ_not_bot : γ ∉ (⊥ : Subfield (galoisQuadExt 3)) := by
    rw [mem_bot_subfield_iff hK]
    intro hsq
    have hcsq : c ^ 2 = c := (algebraMap (galoisBaseField 3) (galoisQuadExt 3)).injective
      (by simpa [γ] using hsq)
    have hmul : c * (c + 1) = 0 := by
      rw [mul_add, mul_one, ← sq, hcsq, CharTwo.add_self_eq_zero]
    exact hc1 (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0))
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_not_bot (h0 ▸ (⊥ : Subfield (galoisQuadExt 3)).zero_mem)
  obtain ⟨α, _, hα_tr⟩ := exists_eval_tracePoly_eq_one (L := galoisQuadExt 3) hK hfin
  have hne_id : (permF1 8 γ).eval α ≠ α := by
    have h23 : 2 ^ 3 = 8 := by decide
    have h1 : (permF1 (2 ^ 3) γ).eval α = α + γ := by
      rw [eval_permF1, eval_tracePoly_cube_add_pow_add_two hK hfin, hα_tr, one_pow, mul_one]
    rw [h23] at h1
    rw [h1]
    intro heq
    exact hγ0 (add_left_cancel (heq.trans (add_zero α).symm))
  exact ⟨γ, hγ_mem, hγ_not_bot,
    by simpa using isCompositionalInverse_permF1_invG1 hK hfin hγ_mem,
    by simpa using isCompositionalInverse_permF2_invG2 hK hfin hγ_mem,
    by simpa using isCompositionalInverse_permF3_invG3Base hK hfin hγ_mem,
    by simpa using isCompositionalInverse_permF4_invG4Base hK hfin hγ_mem,
    ⟨α, hne_id⟩⟩

/-- Joint intended-domain instantiation of the odd-degree trace-one and
$\mathbb{F}_{2^2} \setminus \mathbb{F}_2$ theorems on $\mathbb{F}_{64} / \mathbb{F}_8$
(`m = 3`, $q = 8$, $t = 5$), proving simultaneously that `permF3`..`permF6` admit the explicit
inverses `invG3TraceOne`, `invG4TraceOne`, `invG5`, `invG6` and that `permF5` and `permF6` act
non-trivially (unlike the degenerate `m = 1` case). -/
theorem exists_subfieldFour_inverses_m3 :
    let hK := natCard_galoisBaseField (m := 3) (by decide)
    ∃ ω : galoisQuadExt 3,
      ω ∈ subfieldFour (galoisQuadExt 3) hK ∧
      ω ∉ (⊥ : Subfield (galoisQuadExt 3)) ∧
      Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) ω = 1 ∧
      IsCompositionalInverse (permF3 8 ω) (invG3TraceOne 8 5 ω) ∧
      IsCompositionalInverse (permF4 8 ω) (invG4TraceOne 8 5 ω) ∧
      IsCompositionalInverse (permF5 8 ω) (invG5 8 5 ω) ∧
      IsCompositionalInverse (permF6 8 ω) (invG6 8 5 ω) ∧
      (∃ x : galoisQuadExt 3, (permF5 8 ω).eval x ≠ x) ∧
      (∃ x : galoisQuadExt 3, (permF6 8 ω).eval x ≠ x) := by
  dsimp only
  set hK := natCard_galoisBaseField (m := 3) (by decide)
  have hfin : Module.finrank (galoisBaseField 3) (galoisQuadExt 3) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  have hm : Odd 3 := ⟨1, by norm_num⟩
  have ht_pos : 0 < 5 := by decide
  have ht : 3 * 5 ≡ 1 [MOD 2 ^ 3 - 1] := by decide
  have _ : Finite (galoisBaseField 3) := finite_of_natCard_eq_two_pow hK
  have _ : CharP (galoisBaseField 3) 2 := charP_two_of_natCard_eq_two_pow hK
  have _ : CharP (galoisQuadExt 3) 2 := charP_extension_two_of_natCard_eq_two_pow hK
  obtain ⟨ω, hω4, hω2⟩ := exists_mem_subfieldFour_notMem_bot (L := galoisQuadExt 3) hK hfin
  have hω_sq : ω ^ 2 + ω + 1 = 0 := (mem_subfieldFour_and_notMem_bot_iff hK).mp ⟨hω4, hω2⟩
  have hω_tr_eval : (tracePoly (galoisQuadExt 3) (2 ^ 3)).eval ω = 1 :=
    (pow_two_pow_of_sq_add_self_add_one hK hm hω_sq).2
  have hω_tr : Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) ω = 1 :=
    (trace_eq_one_iff_eval_tracePoly hK hfin ω).mpr hω_tr_eval
  have hω0 : ω ≠ 0 := fun h0 ↦ hω2 (h0 ▸ (⊥ : Subfield (galoisQuadExt 3)).zero_mem)
  obtain ⟨a, ha0, ha1⟩ :=
    exists_notMem_zero_one_of_four_le_card (F := galoisBaseField 3) (by rw [hK]; norm_num)
  let aL : galoisQuadExt 3 := algebraMap (galoisBaseField 3) (galoisQuadExt 3) a
  have haL_pow : aL ^ (2 ^ 3) = aL := algebraMap_pow_two_pow hK a
  have h1_pow : (1 : galoisQuadExt 3) ^ (2 ^ 3) = 1 := one_pow _
  have h6_eval :
      (permF6 (2 ^ 3) ω).eval (aL + ω * 1) = aL + ω * (aL ^ 2 * 1 + aL * 1 ^ 2 + 1 ^ 3) :=
    eval_permF6_add_mul hK hm hω4 hω2 haL_pow h1_pow
  have h6_ne : (permF6 8 ω).eval (aL + ω) ≠ aL + ω := by
    have h6' : (permF6 8 ω).eval (aL + ω) = aL + ω * (aL ^ 2 + aL + 1) := by
      simpa using h6_eval
    rw [h6']
    intro heq
    have hmul : ω * (aL ^ 2 + aL + 1) = ω * 1 := by
      simpa using add_left_cancel heq
    have ha_sum : aL ^ 2 + aL = 0 := by
      have h1 := mul_left_cancel₀ hω0 hmul
      exact add_right_cancel (h1.trans (zero_add 1).symm)
    have haK : a * (a + 1) = 0 := (algebraMap (galoisBaseField 3) (galoisQuadExt 3)).injective
      (by simpa [aL, mul_add, sq] using ha_sum)
    exact ha1 (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp haK).resolve_left ha0))
  have h5_ne : (permF5 8 ω).eval (aL + ω + 1) ≠ aL + ω + 1 := by
    intro heq
    apply h6_ne
    have h23 : 2 ^ 3 = 8 := by decide
    have hshift := eval_permF6_add_one hK hfin ω (aL + ω + 1)
    rw [h23] at hshift
    have harg : aL + ω + 1 + 1 = aL + ω := by
      rw [add_assoc (aL + ω), CharTwo.add_self_eq_zero, add_zero]
    rw [harg, heq, harg] at hshift
    exact hshift
  exact ⟨ω, hω4, hω2, hω_tr,
    by simpa using isCompositionalInverse_permF3_invG3TraceOne hK hfin ht_pos ht hω_tr,
    by simpa using isCompositionalInverse_permF4_invG4TraceOne hK hfin ht_pos ht hω_tr,
    by simpa using isCompositionalInverse_permF5_invG5 hK hfin hm hω4 hω2 ht_pos ht,
    by simpa using isCompositionalInverse_permF6_invG6 hK hfin hm hω4 hω2 ht_pos ht,
    ⟨aL + ω + 1, h5_ne⟩, ⟨aL + ω, h6_ne⟩⟩

/-- Separation witness on $\mathbb{F}_{64} / \mathbb{F}_8$ (`m = 3`): there exists
$\gamma \in \mathbb{F}_{64} \setminus \mathbb{F}_{2^2}$ with $\mathrm{Tr}_8^{64}(\gamma) = 1$, so
`permF3 8 γ` and `permF4 8 γ` are permutations with inverses `invG3TraceOne 8 5 γ` and
`invG4TraceOne 8 5 γ`, whereas `permF5 8 γ` and `permF6 8 γ` are NOT permutations. -/
theorem exists_trace_one_notMem_subfieldFour_m3 :
    let hK := natCard_galoisBaseField (m := 3) (by decide)
    ∃ γ : galoisQuadExt 3,
      Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) γ = 1 ∧
      γ ∉ subfieldFour (galoisQuadExt 3) hK ∧
      IsCompositionalInverse (permF3 8 γ) (invG3TraceOne 8 5 γ) ∧
      IsCompositionalInverse (permF4 8 γ) (invG4TraceOne 8 5 γ) ∧
      ¬ (permF5 8 γ).IsPermutation ∧
      ¬ (permF6 8 γ).IsPermutation := by
  classical
  dsimp only
  set hK := natCard_galoisBaseField (m := 3) (by decide)
  have hfin : Module.finrank (galoisBaseField 3) (galoisQuadExt 3) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  have hm : Odd 3 := ⟨1, by norm_num⟩
  have hm1 : 1 < 3 := by decide
  have ht_pos : 0 < 5 := by decide
  have ht : 3 * 5 ≡ 1 [MOD 2 ^ 3 - 1] := by decide
  have _ : Finite (galoisBaseField 3) := finite_of_natCard_eq_two_pow hK
  have _ : Finite (galoisQuadExt 3) := finite_of_finrank_eq_two hK hfin
  have _ : Fintype (galoisQuadExt 3) := Fintype.ofFinite (galoisQuadExt 3)
  let fiber := {x : galoisQuadExt 3 // Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) x = 1}
  have hcard_fiber : Nat.card fiber = 8 := by
    rw [FiniteField.natCard_trace_fiber, hK, hfin]
    norm_num
  have hcard_f4 : Nat.card (subfieldFour (galoisQuadExt 3) hK) = 4 :=
    natCard_subfieldFour hK hfin
  have hex : ∃ z : fiber, (z : galoisQuadExt 3) ∉ subfieldFour (galoisQuadExt 3) hK := by
    by_contra! hall
    let f : fiber → subfieldFour (galoisQuadExt 3) hK := fun z ↦ ⟨z.1, hall z⟩
    have hinj : Function.Injective f := fun z₁ z₂ h ↦
      Subtype.ext (congrArg (Subtype.val : subfieldFour (galoisQuadExt 3) hK → galoisQuadExt 3) h)
    have hle : Nat.card fiber ≤ Nat.card (subfieldFour (galoisQuadExt 3) hK) :=
      Nat.card_le_card_of_injective f hinj
    omega
  obtain ⟨⟨γ, hγ_tr⟩, hγ_not4⟩ := hex
  have h23 : 2 ^ 3 = 8 := by decide
  have hnot5 : ¬ (permF5 8 γ).IsPermutation := by
    have hiff := isPermutation_permF5_iff_of_odd_of_one_lt hK hfin hm hm1 γ
    rw [h23] at hiff
    rw [hiff]
    exact fun h ↦ hγ_not4 h.1
  have hnot6 : ¬ (permF6 8 γ).IsPermutation := by
    have hiff := isPermutation_permF6_iff_of_odd_of_one_lt hK hfin hm hm1 γ
    rw [h23] at hiff
    rw [hiff]
    exact fun h ↦ hγ_not4 h.1
  exact ⟨γ, hγ_tr, hγ_not4,
    by simpa using isCompositionalInverse_permF3_invG3TraceOne hK hfin ht_pos ht hγ_tr,
    by simpa using isCompositionalInverse_permF4_invG4TraceOne hK hfin ht_pos ht hγ_tr,
    hnot5, hnot6⟩

/-- Parity-sharpness and even-degree piecewise witness on $\mathbb{F}_{16} / \mathbb{F}_4$
(`m = 2`, even): an element $\gamma \in \mathbb{F}_{16}$ with $\mathrm{Tr}_4^{16}(\gamma) = 1$
satisfies $\mathrm{Tr}_4^{16}(\gamma + \gamma^2) = 0$ while neither `permF3 4 γ` nor `permF4 4 γ`
permutes $\mathbb{F}_{16}$, whereas for any base parameter $c \in \mathbb{F}_4$ both piecewise
polynomials `invG3 (galoisBaseField 2) 4 0` and `invG4 (galoisBaseField 2) 4 0` are compositional
inverses of `permF3 4` and `permF4 4`. -/
theorem exists_even_degree_trace_one_nonperm_m2 :
    (∃ γ : galoisQuadExt 2,
      Algebra.trace (galoisBaseField 2) (galoisQuadExt 2) (γ + γ ^ 2) = 0 ∧
      ¬ (permF3 4 γ).IsPermutation ∧
      ¬ (permF4 4 γ).IsPermutation) ∧
    ∀ c : galoisBaseField 2,
      let γ := algebraMap (galoisBaseField 2) (galoisQuadExt 2) c
      IsCompositionalInverse (permF3 4 γ) (invG3 (galoisBaseField 2) 4 0 γ) ∧
        IsCompositionalInverse (permF4 4 γ) (invG4 (galoisBaseField 2) 4 0 γ) := by
  have hK : Nat.card (galoisBaseField 2) = 2 ^ 2 := natCard_galoisBaseField (by decide)
  have hfin : Module.finrank (galoisBaseField 2) (galoisQuadExt 2) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  have heven : Even 2 := ⟨1, rfl⟩
  refine ⟨?_, fun c ↦ ?_⟩
  · obtain ⟨γ, hγ_not, hγ_tr_eval⟩ :=
      exists_eval_tracePoly_eq_one (L := galoisQuadExt 2) hK hfin
    have hγ_tr : Algebra.trace (galoisBaseField 2) (galoisQuadExt 2) γ = 1 :=
      (trace_eq_one_iff_eval_tracePoly hK hfin γ).mpr hγ_tr_eval
    have hγ_add_sq : Algebra.trace (galoisBaseField 2) (galoisQuadExt 2) (γ + γ ^ 2) = 0 :=
      (trace_add_sq_eq_zero_iff hK hfin γ).mpr (Or.inr hγ_tr)
    have h22 : 2 ^ 2 = 4 := by decide
    have hnot3 : ¬ (permF3 4 γ).IsPermutation := by
      have hiff := isPermutation_permF3_iff_of_even hK hfin heven γ
      rw [h22] at hiff
      rwa [hiff]
    have hnot4 : ¬ (permF4 4 γ).IsPermutation := by
      have hiff := isPermutation_permF4_iff_of_even hK hfin heven γ
      rw [h22] at hiff
      rwa [hiff]
    exact ⟨γ, hγ_add_sq, hnot3, hnot4⟩
  · dsimp only
    have hmem :
        algebraMap (galoisBaseField 2) (galoisQuadExt 2) c ∈
          Set.range (algebraMap (galoisBaseField 2) (galoisQuadExt 2)) := ⟨c, rfl⟩
    exact ⟨by simpa using isCompositionalInverse_permF3_invG3 (t := 0) hK hfin (Or.inl hmem),
      by simpa using isCompositionalInverse_permF4_invG4 (t := 0) hK hfin (Or.inl hmem)⟩

/-! ### 3. Compiling Counterexamples (`README.md#formalization-notes`) -/

/-- Boundary counterexample on $\mathbb{F}_4 / \mathbb{F}_2$ (`m = 1`, $q = 2$): `1` is odd and
`permF6 (2 ^ 1) 1` permutes $\mathbb{F}_4$, even though $\gamma = 1 \notin \mathbb{F}_{2^2}
\setminus \{1\}$. -/
theorem erratum_intro_thm5_m1_gamma_one :
    let hK := natCard_galoisBaseField (m := 1) (by decide)
    Odd 1 ∧
      (permF6 (2 ^ 1) (1 : galoisQuadExt 1)).IsPermutation ∧
      ¬ ((1 : galoisQuadExt 1) ∈ subfieldFour (galoisQuadExt 1) hK ∧
        (1 : galoisQuadExt 1) ≠ 1) := by
  dsimp only
  set hK := natCard_galoisBaseField (m := 1) (by decide)
  have hfin : Module.finrank (galoisBaseField 1) (galoisQuadExt 1) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  exact ⟨odd_one, isPermutation_permF6_two_pow_one hK hfin 1, fun h ↦ h.2 rfl⟩

/-- Boundary counterexample on $\mathbb{F}_4 / \mathbb{F}_2$ (`m = 1`, $q = 2$): `1` is odd and
`permF5 (2 ^ 1) 1` permutes $\mathbb{F}_4$, even though $\gamma = 1 \notin \mathbb{F}_{2^2}
\setminus \{1\}$. -/
theorem erratum_intro_thm6_m1_gamma_one :
    let hK := natCard_galoisBaseField (m := 1) (by decide)
    Odd 1 ∧
      (permF5 (2 ^ 1) (1 : galoisQuadExt 1)).IsPermutation ∧
      ¬ ((1 : galoisQuadExt 1) ∈ subfieldFour (galoisQuadExt 1) hK ∧
        (1 : galoisQuadExt 1) ≠ 1) := by
  dsimp only
  set hK := natCard_galoisBaseField (m := 1) (by decide)
  have hfin : Module.finrank (galoisBaseField 1) (galoisQuadExt 1) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  exact ⟨odd_one, isPermutation_permF5_two_pow_one hK hfin 1, fun h ↦ h.2 rfl⟩

/-- Nonzero-hypothesis counterexample on $\mathbb{F}_{64} / \mathbb{F}_8$ (`m = 3`, $q = 8$):
$(\beta, \delta) = (0, 1)$ satisfies $\beta \neq c \delta$ for every nonzero $c \in \mathbb{F}_8$,
yet $\beta \delta^q + \delta \beta^q = 0$. -/
theorem erratum_lem1_zero_beta_m3 :
    let β : galoisQuadExt 3 := 0
    let δ : galoisQuadExt 3 := 1
    (∀ c : galoisBaseField 3, c ≠ 0 →
      β ≠ algebraMap (galoisBaseField 3) (galoisQuadExt 3) c * δ) ∧
      β * δ ^ (2 ^ 3) + δ * β ^ (2 ^ 3) = 0 := by
  dsimp only
  refine ⟨fun c hc heq ↦ hc ?_, by norm_num⟩
  rw [mul_one] at heq
  exact (map_eq_zero_iff _ (algebraMap (galoisBaseField 3) (galoisQuadExt 3)).injective).mp
    heq.symm

/-- Parenthesization counterexample on $\mathbb{F}_{64} / \mathbb{F}_8$ (`m = 3`, $q = 8$,
$t = 5$): for every $\gamma \in \mathbb{F}_{64}$ with $\mathrm{Tr}_8^{64}(\gamma) = 1$, the
unparenthesized polynomial $\mathrm{Tr}_8^{64}(1 + \gamma) X + \gamma (\mathrm{Tr}_8^{64}(X))^5$
fails to be a compositional inverse of `permF3 8 γ`, whereas `invG3TraceOne 8 5 γ` succeeds. -/
theorem erratum_thm3_3_unparenthesized_trace_m3 :
    (∃ γ : galoisQuadExt 3, Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) γ = 1) ∧
    ∀ γ : galoisQuadExt 3,
      Algebra.trace (galoisBaseField 3) (galoisQuadExt 3) γ = 1 →
      ¬ IsCompositionalInverse (permF3 8 γ)
          (C ((tracePoly (galoisQuadExt 3) 8).eval (1 + γ)) * X +
            C γ * tracePoly (galoisQuadExt 3) 8 ^ 5) ∧
        IsCompositionalInverse (permF3 8 γ) (invG3TraceOne 8 5 γ) := by
  have hK : Nat.card (galoisBaseField 3) = 2 ^ 3 := natCard_galoisBaseField (by decide)
  have hfin : Module.finrank (galoisBaseField 3) (galoisQuadExt 3) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  have ht_pos : 0 < 5 := by decide
  have ht : 3 * 5 ≡ 1 [MOD 2 ^ 3 - 1] := by decide
  have _ : CharP (galoisQuadExt 3) 2 := charP_extension_two_of_natCard_eq_two_pow hK
  obtain ⟨γ₀, _, hγ₀_eval⟩ := exists_eval_tracePoly_eq_one (L := galoisQuadExt 3) hK hfin
  refine ⟨⟨γ₀, (trace_eq_one_iff_eval_tracePoly hK hfin γ₀).mpr hγ₀_eval⟩, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · intro hbad
    have hγ_eval : (tracePoly (galoisQuadExt 3) 8).eval γ = 1 := by
      simpa using (trace_eq_one_iff_eval_tracePoly hK hfin γ).mp hγ
    have hγ0 : γ ≠ 0 := by
      intro rfl
      have h0 := eval_tracePoly_two_pow_zero (L := galoisQuadExt 3) 3
      norm_num at h0
      rw [h0] at hγ_eval
      exact zero_ne_one hγ_eval
    have h1γ : (tracePoly (galoisQuadExt 3) 8).eval (1 + γ) = 1 := by
      have hadd := eval_tracePoly_add hK (1 : galoisQuadExt 3) γ
      have hone := eval_tracePoly_one (L := galoisQuadExt 3) hK
      norm_num at hadd hone
      rw [hadd, hone, hγ_eval, zero_add]
    let gBad : (galoisQuadExt 3)[X] :=
      C ((tracePoly (galoisQuadExt 3) 8).eval (1 + γ)) * X +
        C γ * tracePoly (galoisQuadExt 3) 8 ^ 5
    have hg_at_γ : gBad.eval γ = 0 := by
      simp [gBad, h1γ, hγ_eval, CharTwo.add_self_eq_zero]
    have hf_at_0 : (permF3 8 γ).eval 0 = 0 := by
      have h0 := eval_tracePoly_two_pow_zero (L := galoisQuadExt 3) 3
      norm_num at h0
      simp [eval_permF3, h0]
    have hcomp := hbad.eval_comp_right γ
    rw [hg_at_γ, hf_at_0] at hcomp
    exact hγ0 hcomp.symm
  · simpa using isCompositionalInverse_permF3_invG3TraceOne hK hfin ht_pos ht hγ

/-- Zero-exponent boundary counterexample at `m = 1` ($q = 2$, $2^1 - 1 = 1$) and `t = 0`:
`3 * 0 ≡ 1 [MOD 2 ^ 1 - 1]` holds modulo `1`, yet `X ^ 0 = 1` is not a compositional inverse of
`X ^ 3` over $\mathbb{F}_2$ and, for $\omega \in \mathbb{F}_4 \setminus \mathbb{F}_2$, none of
`invG3TraceOne 2 0 ω`, `invG4TraceOne 2 0 ω`, `invG5 2 0 ω`, or `invG6 2 0 ω` is a compositional
inverse over $\mathbb{F}_4$. -/
theorem erratum_zero_exp_m1 :
    let hK := natCard_galoisBaseField (m := 1) (by decide)
    Odd 1 ∧
      3 * 0 ≡ 1 [MOD 2 ^ 1 - 1] ∧
      ¬ IsCompositionalInverse (X ^ 3 : (galoisBaseField 1)[X]) (X ^ 0) ∧
      ∃ ω : galoisQuadExt 1,
        ω ∈ subfieldFour (galoisQuadExt 1) hK ∧
        ω ∉ (⊥ : Subfield (galoisQuadExt 1)) ∧
        Algebra.trace (galoisBaseField 1) (galoisQuadExt 1) ω = 1 ∧
        ¬ IsCompositionalInverse (permF3 2 ω) (invG3TraceOne 2 0 ω) ∧
        ¬ IsCompositionalInverse (permF4 2 ω) (invG4TraceOne 2 0 ω) ∧
        ¬ IsCompositionalInverse (permF5 2 ω) (invG5 2 0 ω) ∧
        ¬ IsCompositionalInverse (permF6 2 ω) (invG6 2 0 ω) := by
  dsimp only
  set hK := natCard_galoisBaseField (m := 1) (by decide)
  have hfin : Module.finrank (galoisBaseField 1) (galoisQuadExt 1) = 2 :=
    finrank_galoisBaseField_galoisQuadExt (by decide)
  have _ : CharP (galoisQuadExt 1) 2 := charP_extension_two_of_natCard_eq_two_pow hK
  have hnot_cube : ¬ IsCompositionalInverse (X ^ 3 : (galoisBaseField 1)[X]) (X ^ 0) := by
    intro h
    have h0 := h.eval_comp_right 0
    simp at h0
  obtain ⟨ω, hω4, hω2⟩ := exists_mem_subfieldFour_notMem_bot (L := galoisQuadExt 1) hK hfin
  have hω_sq : ω ^ 2 + ω + 1 = 0 := (mem_subfieldFour_and_notMem_bot_iff hK).mp ⟨hω4, hω2⟩
  have hω_tr_eval : (tracePoly (galoisQuadExt 1) (2 ^ 1)).eval ω = 1 :=
    (pow_two_pow_of_sq_add_self_add_one hK odd_one hω_sq).2
  have hω_tr : Algebra.trace (galoisBaseField 1) (galoisQuadExt 1) ω = 1 :=
    (trace_eq_one_iff_eval_tracePoly hK hfin ω).mpr hω_tr_eval
  have hω0 : ω ≠ 0 := fun h0 ↦ hω2 (h0 ▸ (⊥ : Subfield (galoisQuadExt 1)).zero_mem)
  have hprod : (1 + ω) * ω = 1 := by
    apply CharTwo.add_eq_zero.mp
    linear_combination hω_sq
  have htr0 : (tracePoly (galoisQuadExt 1) 2).eval 0 = 0 := by
    simpa using eval_tracePoly_two_pow_zero (L := galoisQuadExt 1) 1
  have htr_prod : (tracePoly (galoisQuadExt 1) 2).eval ((1 + ω) * ω) = 0 := by
    rw [hprod]
    simpa using eval_tracePoly_one (L := galoisQuadExt 1) hK
  have not_inv_of_eval_eq :
      ∀ {f g : (galoisQuadExt 1)[X]}, g.eval 0 = g.eval ω → ¬ IsCompositionalInverse f g := by
    intro f g heq hinv
    have h1 := hinv.eval_comp_right 0
    have h2 := hinv.eval_comp_right ω
    rw [heq, h2] at h1
    exact hω0 h1
  refine ⟨odd_one, by decide, hnot_cube, ω, hω4, hω2, hω_tr, ?_, ?_, ?_, ?_⟩
  · exact not_inv_of_eval_eq (by simp [eval_invG3TraceOne, htr0, htr_prod])
  · exact not_inv_of_eval_eq (by simp [eval_invG4TraceOne, htr0, htr_prod])
  · exact not_inv_of_eval_eq (by simp [eval_invG5, htr0, htr_prod])
  · exact not_inv_of_eval_eq (by simp [eval_invG6, htr0, htr_prod])

end Papers.arxiv_2601_02919
