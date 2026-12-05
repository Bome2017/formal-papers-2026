module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
"The first fatal axiom for weakened sequential products on finite MV-effect algebras: Local
obstruction, exact low-rank classification, and the rank-one boundary case",
arXiv:2604.03324 (v1), https://arxiv.org/abs/2604.03324v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_03324.Defs

import Mathlib.Tactic.TFAE

/-!
# Finite Isotropic Atom Obstruction, One-Atom Chains, and Finite MV-Effect Threshold

This module formalizes Section 4 of `arXiv:2604.03324v1`
(`finite_mv_sequential_article_novelty.tex`, lines 214–315):

1. **Finite isotropic atom obstruction**: any effect algebra
   containing an atom $p$ with $2 \le \mathrm{ord}(p) < \infty$ admits no `(S1)`–`(S4)` operation.
2. **Finite one-atom chain structure**: every finite effect algebra
   with a unique atom $p$ is the finite chain $\{0, p, 2p, \dots, \mathrm{ord}(p) p = 1\}$ up to
   effect algebra isomorphism, and admits no `(S1)`–`(S4)` operation when $\mathrm{ord}(p) \ge 2$.
3. **Threshold theorem for finite MV-effect algebras**: for a
   finite MV-effect algebra $E$, being Boolean, admitting an `(S1)`–`(S4)` operation, and admitting
   a Gudder–Greechie sequential product are all equivalent; hence `(S4)` is the first fatal axiom.

## Main declarations

- `Papers.arxiv_2604_03324.not_exists_isS1234_of_atom_isotropicIndex`: Theorem 4.1.
- `Papers.arxiv_2604_03324.existsUnique_paddNSMul_of_unique_atom`,
  `Papers.arxiv_2604_03324.one_eq_paddNSMul_of_unique_atom`,
  `Papers.arxiv_2604_03324.uniqueAtomChainIso`,
  `Papers.arxiv_2604_03324.not_exists_isS1234_of_unique_atom`: Proposition 4.3.
- `Papers.arxiv_2604_03324.finite_mv_threshold_tfae`,
  `Papers.arxiv_2604_03324.isBooleanEffectAlgebra_iff_exists_isS1234`,
  `Papers.arxiv_2604_03324.isBooleanEffectAlgebra_iff_exists_isSequentialProduct`,
  `Papers.arxiv_2604_03324.first_fatal_axiom_finite_mv`: Theorem 4.4.

## Source correspondence

- `\label{thm:finite-isotropic-atom}` (`finite_mv_sequential_article_novelty.tex:217–223`):
  `not_exists_isS1234_of_atom_isotropicIndex`.
- `\label{prop:one-atom-chain}` (`finite_mv_sequential_article_novelty.tex:279–285`):
  `existsUnique_paddNSMul_of_unique_atom`, `one_eq_paddNSMul_of_unique_atom`,
  `uniqueAtomChainIso`, `not_exists_isS1234_of_unique_atom`.
- `\label{thm:finite-mv-threshold}` (`finite_mv_sequential_article_novelty.tex:295–303`):
  `finite_mv_threshold_tfae`, `isBooleanEffectAlgebra_iff_exists_isS1234`,
  `isBooleanEffectAlgebra_iff_exists_isSequentialProduct`, `first_fatal_axiom_finite_mv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03324

open PaperLib
open EffectAlgebra

/-! ### 1. Finite Isotropic Atom Obstruction (Theorem 4.1) -/

section AtomObstruction

/-- **Theorem 4.1 (Finite isotropic atom obstruction)** (`\label{thm:finite-isotropic-atom}`,
`finite_mv_sequential_article_novelty.tex:217–223`): if an effect algebra $E$ contains an atom $p$
with $2 \le \mathrm{ord}(p) < \infty$, then $E$ admits no `(S1)`–`(S4)` operation. -/
theorem not_exists_isS1234_of_atom_isotropicIndex {E : Type*} [EffectAlgebra E]
    {p : E} (hp : IsEffectAtom p) (hlo : (2 : ℕ∞) ≤ isotropicIndex p)
    (hhi : isotropicIndex p < ⊤) :
    ¬ ∃ op : E → E → E, IsS1234 op := by
  rintro ⟨op, hop⟩
  obtain ⟨hS1, _, _, hS4⟩ := isS1234_iff.mp hop
  obtain ⟨hp_ne0, hp_min⟩ := isEffectAtom_iff.mp hp
  rcases hidx : isotropicIndex p with _ | n
  · rw [hidx] at hhi
    exact not_lt_of_ge le_top hhi
  · rw [hidx] at hlo
    have hn2 : 2 ≤ n := ENat.natCast_le_natCast.mp (show ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) from hlo)
    obtain ⟨hnp_some, hnp_succ_none⟩ := isotropicIndex_eq_coe_iff.mp hidx
    obtain ⟨np, hnp⟩ := Option.isSome_iff_exists.mp hnp_some
    let q : E := orthCompl np
    have hnp_q : padd np q = some 1 := padd_orthCompl np
    -- Equation (4.1): p = op p 1 = op p (np ⊕ q) = n (op p p) ⊕ (op p q).
    have hp_row : padd (op p np) (op p q) = some p := by
      have h1 := isS1_iff_padd.mp hS1 p np q 1 hnp_q
      rwa [right_unit_of_isS1234 hop p] at h1
    have h_nsmul_pp : paddNSMul n (op p p) = some (op p np) :=
      (isS1_iff.mp hS1 p).map_paddNSMul hnp
    have hop_np_le_p : op p np ≤ p := le_of_padd_eq_some hp_row
    have hop_pp_le_np : op p p ≤ op p np := by
      have h1_pp : paddNSMul 1 (op p p) = some (op p p) := paddNSMul_one (op p p)
      exact paddNSMul_le_of_le (by omega : 1 ≤ n) h1_pp h_nsmul_pp
    have hop_pp_le_p : op p p ≤ p := hop_pp_le_np.trans hop_np_le_p
    -- Step 1: prove op p p = 0 (ruling out op p p = p by cancellation on 2p ≤ np ≤ p).
    have h_pp_zero : op p p = 0 := by
      rcases hp_min (op p p) hop_pp_le_p with h0 | hpp
      · exact h0
      · exfalso
        have h_nsmul_eq : paddNSMul n p = some (op p np) := by
          simpa [hpp] using h_nsmul_pp
        have hnp_eq : np = op p np := Option.some.inj (hnp.symm.trans h_nsmul_eq)
        have hnp_le_p : np ≤ p := hnp_eq ▸ hop_np_le_p
        have h1_p : paddNSMul 1 p = some p := paddNSMul_one p
        have hlt : p < np := paddNSMul_lt_of_lt_of_ne_zero hp_ne0 (by omega : 1 < n) h1_p hnp
        exact not_lt_of_ge hnp_le_p hlt
    -- Step 2: since p ∣ p, (S4) yields p ∣ p', so p' ∘ p = p ∘ p' = p.
    have hp_comm_self : SeqComm op p p := seqComm_iff.mpr rfl
    have hp_comm_compl : SeqComm op p (orthCompl p) := (isS4_iff.mp hS4 p p hp_comm_self).1
    have hp_compl : op p (orthCompl p) = p := by
      have hsum : padd (op p p) (op p (orthCompl p)) = some p := by
        have h1 := isS1_iff_padd.mp hS1 p p (orthCompl p) 1 (padd_orthCompl p)
        rwa [right_unit_of_isS1234 hop p] at h1
      rw [h_pp_zero, zero_padd, Option.some.injEq] at hsum
      exact hsum
    have hcompl_p : op (orthCompl p) p = p :=
      (seqComm_iff.mp hp_comm_compl).symm.trans hp_compl
    -- Step 3: apply right unit to p' on 1 = np ⊕ q to get p' = np ⊕ (p' ∘ q),
    -- hence (n + 1)p exists.
    have hcompl_np : paddNSMul n p = some (op (orthCompl p) np) := by
      simpa [hcompl_p] using (isS1_iff.mp hS1 (orthCompl p)).map_paddNSMul hnp
    have hop_compl_np_eq : op (orthCompl p) np = np :=
      Option.some.inj (hcompl_np.symm.trans hnp)
    have hcompl_row : padd np (op (orthCompl p) q) = some (orthCompl p) := by
      have h1 := isS1_iff_padd.mp hS1 (orthCompl p) np q 1 hnp_q
      rwa [right_unit_of_isS1234 hop (orthCompl p), hop_compl_np_eq] at h1
    have hnp_le_compl : np ≤ orthCompl p := le_of_padd_eq_some hcompl_row
    have horth_np_p : Orthogonal np p := orthogonal_iff_le_orthCompl.mpr hnp_le_compl
    obtain ⟨s, hs⟩ := orthogonal_iff_exists.mp horth_np_p
    have hsucc_some : paddNSMul (n + 1) p = some s := by
      rw [paddNSMul_succ, hnp, Option.bind_some]
      exact hs
    rw [hnp_succ_none] at hsucc_some
    cases hsucc_some

end AtomObstruction

/-! ### 2. Finite Effect Algebras with a Unique Atom (Proposition 4.3) -/

section UniqueAtomChain

/-- **Proposition 4.3 (chain representation)** (`\label{prop:one-atom-chain}`,
`finite_mv_sequential_article_novelty.tex:279–285`): in a finite effect algebra $E$ with a unique
atom $p$, every element $x \in E$ is of the form $k p$ for a unique
$k \in \{0, 1, \dots, \mathrm{ord}(p)\}$. -/
theorem existsUnique_paddNSMul_of_unique_atom {E : Type*} [EffectAlgebra E] [Finite E]
    {p : E} (hp : IsEffectAtom p) (huniq : ∀ q : E, IsEffectAtom q → q = p) (x : E) :
    ∃! k : ℕ, k ≤ natIsotropicIndex p ∧ paddNSMul k p = some x := by
  classical
  have hp_ne0 : p ≠ 0 := (isEffectAtom_iff.mp hp).1
  have hex : ∀ y : E, ∃ k : ℕ, paddNSMul k p = some y := by
    intro z
    refine WellFounded.induction (C := fun y ↦ ∃ k : ℕ, paddNSMul k p = some y)
      (Finite.wellFounded_of_trans_of_irrefl (· < ·)) z ?_
    intro y ih
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, paddNSMul_zero p⟩
    · obtain ⟨q, hq_atom, hqy⟩ := isEffectAtomic_of_finite y hy0
      have hqp : q = p := huniq q hq_atom
      subst hqp
      obtain ⟨y₁, hy₁⟩ := exists_padd_of_le hqy
      have hlt : y₁ < y := by
        refine lt_of_le_of_ne (le_of_padd_eq_some (padd_comm q y₁ ▸ hy₁)) ?_
        intro heq
        subst heq
        exact hp_ne0 (eq_of_padd_eq_right hy₁ (zero_padd y₁))
      obtain ⟨k₁, hk₁⟩ := ih y₁ hlt
      refine ⟨k₁ + 1, ?_⟩
      rw [paddNSMul_succ, hk₁, Option.bind_some, padd_comm]
      exact hy₁
  obtain ⟨k, hk⟩ := hex x
  have hk_le : k ≤ natIsotropicIndex p := by
    have hle : (k : ℕ∞) ≤ isotropicIndex p := coe_le_isotropicIndex (by simp [hk])
    rw [← coe_natIsotropicIndex hp_ne0] at hle
    exact ENat.natCast_le_natCast.mp hle
  refine ⟨k, ⟨hk_le, hk⟩, fun m ⟨_, hm⟩ ↦ ?_⟩
  rcases lt_trichotomy m k with hlt | heq | hgt
  · exact absurd rfl (paddNSMul_lt_of_lt_of_ne_zero hp_ne0 hlt hm hk).ne
  · exact heq
  · exact absurd rfl (paddNSMul_lt_of_lt_of_ne_zero hp_ne0 hgt hk hm).ne

/-- **Proposition 4.3 (top multiple)**: in a finite effect algebra
with a unique atom $p$, $\mathrm{ord}(p) p = 1$. -/
theorem one_eq_paddNSMul_of_unique_atom {E : Type*} [EffectAlgebra E] [Finite E]
    {p : E} (hp : IsEffectAtom p) (huniq : ∀ q : E, IsEffectAtom q → q = p) :
    paddNSMul (natIsotropicIndex p) p = some 1 := by
  have hp_ne0 : p ≠ 0 := (isEffectAtom_iff.mp hp).1
  obtain ⟨k, ⟨hk_le, hk⟩, _⟩ := existsUnique_paddNSMul_of_unique_atom hp huniq (1 : E)
  have hkn : k = natIsotropicIndex p := by
    by_contra hne
    have hlt : k + 1 ≤ natIsotropicIndex p := Nat.lt_of_le_of_ne hk_le hne
    have hsome : (paddNSMul (k + 1) p).isSome :=
      paddNSMul_isSome_of_le (paddNSMul_natIsotropicIndex_isSome hp_ne0) hlt
    rw [paddNSMul_succ, hk, Option.bind_some] at hsome
    exact hp_ne0 (eq_zero_of_padd_one hsome)
  rwa [← hkn]

/-- **Proposition 4.3 (isomorphism with $C_{\mathrm{ord}(p)}$)**:
every finite effect algebra $E$ with a unique atom $p$ is isomorphic to the finite chain
`Chain (natIsotropicIndex p)`. -/
noncomputable def uniqueAtomChainIso {E : Type*} [EffectAlgebra E] [Finite E]
    {p : E} (hp : IsEffectAtom p) (huniq : ∀ q : E, IsEffectAtom q → q = p) :
    EffectAlgIso E (Chain (natIsotropicIndex p)) := by
  have hp_ne0 : p ≠ 0 := (isEffectAtom_iff.mp hp).1
  let n : ℕ := natIsotropicIndex p
  have hex : ∀ x : E, ∃! k : ℕ, k ≤ n ∧ paddNSMul k p = some x :=
    existsUnique_paddNSMul_of_unique_atom hp huniq
  let toChain : E → Chain n := fun x ↦ ⟨(hex x).choose, (hex x).choose_spec.1.1⟩
  have hto_spec : ∀ x : E, paddNSMul (toChain x).val p = some x :=
    fun x ↦ (hex x).choose_spec.1.2
  have hsome_of_le : ∀ c : Chain n, (paddNSMul c.val p).isSome :=
    fun c ↦ paddNSMul_isSome_of_le (paddNSMul_natIsotropicIndex_isSome hp_ne0) c.le_bound
  let fromChain : Chain n → E := fun c ↦ (paddNSMul c.val p).get (hsome_of_le c)
  have hfrom_spec : ∀ c : Chain n, paddNSMul c.val p = some (fromChain c) :=
    fun c ↦ (Option.some_get (hsome_of_le c)).symm
  refine
    { toEquiv :=
        { toFun := toChain
          invFun := fromChain
          left_inv := fun x ↦ Option.some.inj ((hfrom_spec (toChain x)).symm.trans (hto_spec x))
          right_inv := fun c ↦ Chain.ext <|
            ((hex (fromChain c)).choose_spec.2 c.val ⟨c.le_bound, hfrom_spec c⟩).symm }
      map_one' := Chain.ext <|
        ((hex 1).choose_spec.2 n ⟨le_rfl, one_eq_paddNSMul_of_unique_atom hp huniq⟩).symm
      map_orthogonal_iff' := fun {x y} ↦ by
        rw [Chain.orthogonal_iff_add_le, orthogonal_iff_exists]
        constructor
        · intro hle
          have hadd := paddNSMul_add (toChain x).val (toChain y).val p
          rw [hto_spec x, hto_spec y, optPadd_some] at hadd
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
            (paddNSMul_isSome_of_le (paddNSMul_natIsotropicIndex_isSome hp_ne0) hle)
          exact ⟨s, hadd.symm.trans hs⟩
        · rintro ⟨s, hs⟩
          have hadd := paddNSMul_add (toChain x).val (toChain y).val p
          rw [hto_spec x, hto_spec y, optPadd_some, hs] at hadd
          have hle : (((toChain x).val + (toChain y).val : ℕ) : ℕ∞) ≤ isotropicIndex p :=
            coe_le_isotropicIndex (by simp [hadd])
          rw [← coe_natIsotropicIndex hp_ne0] at hle
          exact ENat.natCast_le_natCast.mp hle
      map_oadd' := fun {x y} hxy ↦ by
        apply Chain.ext
        have hadd := paddNSMul_add (toChain x).val (toChain y).val p
        rw [hto_spec x, hto_spec y, optPadd_some, padd_eq_some_oadd hxy] at hadd
        have hle : (toChain x).val + (toChain y).val ≤ n := by
          have hc : (((toChain x).val + (toChain y).val : ℕ) : ℕ∞) ≤ isotropicIndex p :=
            coe_le_isotropicIndex (by simp [hadd])
          rw [← coe_natIsotropicIndex hp_ne0] at hc
          exact ENat.natCast_le_natCast.mp hc
        have h_lhs : (toChain (oadd x y)).val = (toChain x).val + (toChain y).val :=
          ((hex (oadd x y)).choose_spec.2 _ ⟨hle, hadd⟩).symm
        have hc_orth : Orthogonal (toChain x) (toChain y) :=
          Chain.orthogonal_iff_add_le.mpr hle
        have h_rhs : (toChain x).val + (toChain y).val = (oadd (toChain x) (toChain y)).val :=
          Chain.padd_eq_some_iff.mp (padd_eq_some_oadd hc_orth)
        exact h_lhs.trans h_rhs }

/-- **Proposition 4.3 (obstruction consequence)**: if a finite
effect algebra $E$ has a unique atom $p$ with $\mathrm{ord}(p) \ge 2$, then $E$ admits no
`(S1)`–`(S4)` operation. -/
theorem not_exists_isS1234_of_unique_atom {E : Type*} [EffectAlgebra E] [Finite E]
    {p : E} (hp : IsEffectAtom p) (huniq : ∀ q : E, IsEffectAtom q → q = p)
    (hord : (2 : ℕ∞) ≤ isotropicIndex p) :
    ¬ ∃ op : E → E → E, IsS1234 op := by
  have hp_ne0 : p ≠ 0 := (isEffectAtom_iff.mp hp).1
  have h1 : paddNSMul (natIsotropicIndex p) p = some 1 :=
    one_eq_paddNSMul_of_unique_atom hp huniq
  have hnone : paddNSMul (natIsotropicIndex p + 1) p = none := by
    rw [paddNSMul_succ, h1, Option.bind_some]
    by_contra hne
    exact hp_ne0 (eq_zero_of_padd_one (Option.isSome_iff_ne_none.mpr hne))
  have hidx : isotropicIndex p = (natIsotropicIndex p : ℕ∞) :=
    isotropicIndex_eq_coe_iff.mpr ⟨by simp [h1], hnone⟩
  exact not_exists_isS1234_of_atom_isotropicIndex hp hord (hidx ▸ ENat.natCast_lt_top _)

end UniqueAtomChain

/-! ### 3. Threshold Theorem for Finite MV-Effect Algebras (Theorem 4.4) -/

section MVThreshold

/-- **Theorem 4.4 (Threshold theorem for finite MV-effect algebras)**
(`\label{thm:finite-mv-threshold}`, `finite_mv_sequential_article_novelty.tex:295–303`): for a
finite MV-effect algebra $E$, the following are equivalent:
(i) $E$ is Boolean;
(ii) $E$ admits an `(S1)`–`(S4)` operation;
(iii) $E$ admits a Gudder–Greechie sequential product. -/
theorem finite_mv_threshold_tfae (E : Type*) [EffectAlgebra E] [Finite E]
    (hMV : IsMVEffectAlgebra E) :
    List.TFAE
      [IsBooleanEffectAlgebra E,
       ∃ op : E → E → E, IsS1234 op,
       ∃ op : E → E → E, IsSequentialProduct op] := by
  tfae_have 1 → 3 := fun hB ↦ hB.exists_isSequentialProduct
  tfae_have 3 → 2 := fun ⟨op, hop⟩ ↦ ⟨op, isS1234_of_isSequentialProduct hop⟩
  tfae_have 2 → 1 := by
    rintro ⟨op, hop⟩
    obtain ⟨r, u, hu_pos, ⟨e⟩⟩ := exists_simplicialInterval_iso_of_isMVEffectAlgebra hMV
    have hop_u : IsS1234 (conjOp e op) := (isS1234_conjOp_iff e).mpr hop
    have hu_le1 : ∀ i : Fin r, u i ≤ 1 := by
      intro i
      by_contra hgt
      have hu2 : (2 : ℕ∞) ≤ isotropicIndex (basisVec u hu_pos i) := by
        rw [isotropicIndex_basisVec hu_pos i]
        change ((2 : ℕ) : ℕ∞) ≤ (u i : ℕ∞)
        exact ENat.natCast_le_natCast.mpr (by omega)
      have hlt_top : isotropicIndex (basisVec u hu_pos i) < ⊤ := by
        rw [isotropicIndex_basisVec hu_pos i]
        exact ENat.natCast_lt_top (u i)
      exact not_exists_isS1234_of_atom_isotropicIndex (isEffectAtom_basisVec hu_pos i)
        hu2 hlt_top ⟨conjOp e op, hop_u⟩
    exact e.isBooleanEffectAlgebra_iff.mpr
      ((isBooleanEffectAlgebra_simplicialInterval_iff u).mpr hu_le1)
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Theorem 4.4: a finite MV-effect
algebra is Boolean if and only if it admits an `(S1)`–`(S4)` operation. -/
theorem isBooleanEffectAlgebra_iff_exists_isS1234 {E : Type*} [EffectAlgebra E] [Finite E]
    (hMV : IsMVEffectAlgebra E) :
    IsBooleanEffectAlgebra E ↔ ∃ op : E → E → E, IsS1234 op :=
  (finite_mv_threshold_tfae E hMV).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Theorem 4.4: a finite MV-effect
algebra is Boolean if and only if it admits a sequential product. -/
theorem isBooleanEffectAlgebra_iff_exists_isSequentialProduct {E : Type*} [EffectAlgebra E]
    [Finite E] (hMV : IsMVEffectAlgebra E) :
    IsBooleanEffectAlgebra E ↔ ∃ op : E → E → E, IsSequentialProduct op :=
  (finite_mv_threshold_tfae E hMV).out 1 3

/-- **Sharp threshold summary** (`\label{thm:finite-mv-threshold}`, line 302): `(S4)` is the first
fatal axiom for finite MV-effect algebras — every finite MV-effect algebra admits an `(S1)`–`(S3)`
operation, `(S4)` forces Booleanity, and there exists a finite non-Boolean MV-effect algebra
(`Chain 2`) admitting an `(S1)`–`(S3)` operation yet no `(S1)`–`(S4)` operation. -/
theorem first_fatal_axiom_finite_mv.{u} :
    (∀ (E : Type u) [EffectAlgebra E] [Finite E], IsMVEffectAlgebra E →
      ∃ op : E → E → E, IsS123 op) ∧
    (∀ (E : Type u) [EffectAlgebra E] [Finite E], IsMVEffectAlgebra E →
      ((∃ op : E → E → E, IsS1234 op) ↔ IsBooleanEffectAlgebra E)) ∧
    (IsMVEffectAlgebra (Chain 2) ∧ ¬ IsBooleanEffectAlgebra (Chain 2) ∧
      (∃ op : Chain 2 → Chain 2 → Chain 2, IsS123 op) ∧
      ¬ ∃ op : Chain 2 → Chain 2 → Chain 2, IsS1234 op) := by
  refine ⟨fun E _ _ _ ↦ exists_isS123 E,
    fun E _ _ hMV ↦ (isBooleanEffectAlgebra_iff_exists_isS1234 hMV).symm,
    isMVEffectAlgebra_chain 2, ?_, exists_isS123 (Chain 2), ?_⟩
  · intro hB
    have hB' : IsBooleanEffectAlgebra (SimplicialInterval ![2]) :=
      (simplicialIntervalSingletonIso 2).isBooleanEffectAlgebra_iff.mpr hB
    have hle := (isBooleanEffectAlgebra_simplicialInterval_iff ![2]).mp hB' 0
    simp at hle
  · intro hex
    have hB : IsBooleanEffectAlgebra (Chain 2) :=
      (isBooleanEffectAlgebra_iff_exists_isS1234 (isMVEffectAlgebra_chain 2)).mpr hex
    have hB' : IsBooleanEffectAlgebra (SimplicialInterval ![2]) :=
      (simplicialIntervalSingletonIso 2).isBooleanEffectAlgebra_iff.mpr hB
    have hle := (isBooleanEffectAlgebra_simplicialInterval_iff ![2]).mp hB' 0
    simp at hle

/-- Joint-hypothesis non-vacuity witnesses for Theorems 3.3, 4.1, and 4.4 and Proposition 4.3:
(1) the 3-element chain `SimplicialInterval ![2]` has a unique atom of isotropic index `2`
    (`2 ≤ ord p < ⊤`), and
(2) the 4-element Boolean algebra `SimplicialInterval ![1, 1]` is a non-trivial finite Boolean
    MV-effect algebra admitting an `(S1)`–`(S4)` operation and a sequential product. -/
theorem obstruction_and_threshold_witnesses :
    (∃ p : SimplicialInterval ![2],
      IsEffectAtom p ∧ (∀ q : SimplicialInterval ![2], IsEffectAtom q → q = p) ∧
      (2 : ℕ∞) ≤ isotropicIndex p ∧ isotropicIndex p < ⊤) ∧
    (IsMVEffectAlgebra (SimplicialInterval ![1, 1]) ∧
      IsBooleanEffectAlgebra (SimplicialInterval ![1, 1]) ∧
      (∃ op : SimplicialInterval ![1, 1] → SimplicialInterval ![1, 1] →
        SimplicialInterval ![1, 1], IsS1234 op ∧ IsSequentialProduct op)) := by
  have hu2 : ∀ i : Fin 1, 0 < (![2] : Fin 1 → ℕ) i := fun i ↦ by
    rw [Fin.eq_zero i]; simp
  refine ⟨⟨basisVec ![2] hu2 0, isEffectAtom_basisVec hu2 0, fun q hq ↦ ?_, ?_, ?_⟩,
    isMVEffectAlgebra_simplicialInterval ![1, 1], ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (isEffectAtom_simplicialInterval_iff hu2).mp hq
    rw [Fin.eq_zero i]
  · rw [isotropicIndex_basisVec hu2 0]
    simp
  · rw [isotropicIndex_basisVec hu2 0]
    exact ENat.natCast_lt_top 2
  · exact (isBooleanEffectAlgebra_simplicialInterval_iff ![1, 1]).mpr fun i ↦ by
      fin_cases i <;> simp
  · have hB : IsBooleanEffectAlgebra (SimplicialInterval ![1, 1]) :=
      (isBooleanEffectAlgebra_simplicialInterval_iff ![1, 1]).mpr fun i ↦ by
        fin_cases i <;> simp
    obtain ⟨op, hop⟩ := hB.exists_isSequentialProduct
    exact ⟨op, isS1234_of_isSequentialProduct hop, hop⟩

end MVThreshold

end Papers.arxiv_2604_03324
