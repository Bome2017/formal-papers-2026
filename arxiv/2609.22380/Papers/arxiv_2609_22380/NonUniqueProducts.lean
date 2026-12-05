module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
"A Machine-Checked Proof that Gardam's A2-tilde Lattice Does Not Have Unique Products",
arXiv:2609.22380 (v1), https://arxiv.org/abs/2609.22380. Original paper copyright (c) 2026
Ibrahim Mian, Shayaan Siddique, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2609.22380/README.md.
-/

public import Papers.arxiv_2609_22380.Distinctness

/-!
# Non-Unique Products in Gardam's $\tilde{A}_2$ Lattice

This module completes the formalization of `arXiv:2609.22380v1` by proving that the signed relator
words `relatorWord1` and `relatorWord2` represent the defining relators `relator1` and `relator2`
of Gardam's $\tilde{A}_2$ lattice
$$\Gamma = \bigl\langle a, b \;\bigm|\;
  a b a^2 b^{-1} a^2 b^{-2},\; a b^3 a b^4 a^{-1} b \bigr\rangle$$
in `FreeGroup (Fin 2)`, establishing normal-closure soundness for conjugated-relator equality
certificates and for the $896$-entry checker `checkOnePartnerCert`, formulating the general
partner-certificate criteria for failure of `UniqueMul` and `UniqueProds` on finite sets and
finite lists, and deriving `¬ UniqueProds Gamma`.

## Main declarations

- `Papers.arxiv_2609_22380.mk_relatorWord1`, `Papers.arxiv_2609_22380.mk_relatorWord2`,
  `Papers.arxiv_2609_22380.evalWord_relatorWord1`, `Papers.arxiv_2609_22380.evalWord_relatorWord2`,
  `Papers.arxiv_2609_22380.evalWord_reduce`: identification of the signed relator words with
  `relator1` and `relator2` in `FreeGroup (Fin 2)` and triviality of their evaluations in `Gamma`.
- `Papers.arxiv_2609_22380.evalWord_eq_one_iff_mk_mem_normalClosure`,
  `Papers.arxiv_2609_22380.evalWord_eq_of_mk_mul_inv_mem_normalClosure`,
  `Papers.arxiv_2609_22380.mk_expandTriple_mem_normalClosure`,
  `Papers.arxiv_2609_22380.mk_expandTriples_mem_normalClosure`,
  `Papers.arxiv_2609_22380.evalWord_expandTriple`,
  `Papers.arxiv_2609_22380.evalWord_expandTriples`,
  `Papers.arxiv_2609_22380.mk_mul_inv_mem_normalClosure_of_reduce_eq`,
  `Papers.arxiv_2609_22380.evalWord_eq_of_reduce_eq_expandTriples`,
  `Papers.arxiv_2609_22380.evalWord_mul_eq_of_reduce_eq_expandTriples`: normal-closure membership
  and soundness of free-reduction conjugated-relator equality certificates in `Gamma`.
- `Papers.arxiv_2609_22380.sound_of_checkOnePartnerCert`,
  `Papers.arxiv_2609_22380.expandTriple_example`,
  `Papers.arxiv_2609_22380.example_cert_product_coincidence`,
  `Papers.arxiv_2609_22380.psi_separates_every_partner_v`: soundness of `checkOnePartnerCert`, the
  worked single-relator product coincidence $(a b a^2) b^{-1} = 1 \cdot (b^2 a^{-2})$, and
  $\psi$-separation of $v$ from $v'$ across all $896$ partner certificates.
- `Papers.arxiv_2609_22380.left_ne_iff_right_ne_of_mul_eq`,
  `Papers.arxiv_2609_22380.pair_ne_iff_right_ne_of_mul_eq`,
  `Papers.arxiv_2609_22380.not_uniqueMul_of_forall_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueProds_of_forall_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueProds_of_nonempty_lists_exists_partner`: general partner
  criteria for refuting `UniqueMul` and `UniqueProds` on nonempty finite subsets and nonempty lists.
- `Papers.arxiv_2609_22380.forall_map_evalWord_exists_partner`,
  `Papers.arxiv_2609_22380.forall_witnessSets_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueMul_witnessSets`,
  `Papers.arxiv_2609_22380.exists_nonUniqueProduct_witness_gamma`,
  `Papers.arxiv_2609_22380.gamma_not_uniqueProds`: witness-level failure of unique multiplication on
  the $32$-element and $28$-element subsets of `Gamma` and the main theorem `¬ UniqueProds Gamma`.

## Source correspondence

- `\label{eq:presentation}` and `\label{sec:lean}`:
  `Papers.arxiv_2609_22380.mk_relatorWord1`, `Papers.arxiv_2609_22380.mk_relatorWord2`,
  `Papers.arxiv_2609_22380.evalWord_relatorWord1`, `Papers.arxiv_2609_22380.evalWord_relatorWord2`,
  `Papers.arxiv_2609_22380.evalWord_reduce`.
- `\label{sec:whatcert}`:
  `Papers.arxiv_2609_22380.left_ne_iff_right_ne_of_mul_eq`,
  `Papers.arxiv_2609_22380.pair_ne_iff_right_ne_of_mul_eq`,
  `Papers.arxiv_2609_22380.evalWord_eq_one_iff_mk_mem_normalClosure`,
  `Papers.arxiv_2609_22380.evalWord_eq_of_mk_mul_inv_mem_normalClosure`,
  `Papers.arxiv_2609_22380.not_uniqueMul_of_forall_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueProds_of_forall_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueProds_of_nonempty_lists_exists_partner`.
- `\label{sec:eqcerts}`, `\label{eq:conjrel}`, and `\label{ex:cert}`:
  `Papers.arxiv_2609_22380.mk_expandTriple_mem_normalClosure`,
  `Papers.arxiv_2609_22380.mk_expandTriples_mem_normalClosure`,
  `Papers.arxiv_2609_22380.evalWord_expandTriple`,
  `Papers.arxiv_2609_22380.evalWord_expandTriples`,
  `Papers.arxiv_2609_22380.mk_mul_inv_mem_normalClosure_of_reduce_eq`,
  `Papers.arxiv_2609_22380.evalWord_eq_of_reduce_eq_expandTriples`,
  `Papers.arxiv_2609_22380.evalWord_mul_eq_of_reduce_eq_expandTriples`,
  `Papers.arxiv_2609_22380.expandTriple_example`,
  `Papers.arxiv_2609_22380.example_cert_product_coincidence`.
- `\label{sec:distcerts}`, `\label{sec:results}`, and `\label{tab:summary}`:
  `Papers.arxiv_2609_22380.psi_separates_every_partner_v`.
- `\label{thm:gardam}` and `\label{sec:lean}`:
  `Papers.arxiv_2609_22380.sound_of_checkOnePartnerCert`,
  `Papers.arxiv_2609_22380.forall_map_evalWord_exists_partner`,
  `Papers.arxiv_2609_22380.forall_witnessSets_exists_partner`,
  `Papers.arxiv_2609_22380.not_uniqueMul_witnessSets`,
  `Papers.arxiv_2609_22380.exists_nonUniqueProduct_witness_gamma`,
  `Papers.arxiv_2609_22380.gamma_not_uniqueProds`.

-/

public section

namespace Papers.arxiv_2609_22380

/-! ### Relator Word Bridges and Free-Reduction Invariance -/

private lemma mk_cons_cons (p q : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    FreeGroup.mk (p :: q :: w) = FreeGroup.mk [p] * FreeGroup.mk (q :: w) := by
  rw [← List.singleton_append, ← FreeGroup.mul_mk]

private lemma mk_singleton_la : FreeGroup.mk [la] = FreeGroup.of 0 := by
  rw [la_def]
  rfl

private lemma mk_singleton_lA : FreeGroup.mk [lA] = (FreeGroup.of 0)⁻¹ := by
  rw [lA_def]
  change FreeGroup.mk (FreeGroup.invRev [(0, true)]) = (FreeGroup.of 0)⁻¹
  rw [← FreeGroup.inv_mk]
  rfl

private lemma mk_singleton_lb : FreeGroup.mk [lb] = FreeGroup.of 1 := by
  rw [lb_def]
  rfl

private lemma mk_singleton_lB : FreeGroup.mk [lB] = (FreeGroup.of 1)⁻¹ := by
  rw [lB_def]
  change FreeGroup.mk (FreeGroup.invRev [(1, true)]) = (FreeGroup.of 1)⁻¹
  rw [← FreeGroup.inv_mk]
  rfl

/-- The signed letter word `relatorWord1` represents the first defining relator `relator1`
($a b a^2 b^{-1} a^2 b^{-2}$) in `FreeGroup (Fin 2)`. -/
theorem mk_relatorWord1 : FreeGroup.mk relatorWord1 = relator1 := by
  rw [relatorWord1_def, relator1_def]
  simp only [mk_cons_cons, mk_singleton_la, mk_singleton_lb, mk_singleton_lB, sq, mul_inv_rev,
    mul_assoc]

/-- The signed letter word `relatorWord2` represents the second defining relator `relator2`
($a b^3 a b^4 a^{-1} b$) in `FreeGroup (Fin 2)`. -/
theorem mk_relatorWord2 : FreeGroup.mk relatorWord2 = relator2 := by
  rw [relatorWord2_def, relator2_def]
  simp only [mk_cons_cons, mk_singleton_la, mk_singleton_lA, mk_singleton_lb, pow_succ, pow_zero,
    one_mul, mul_assoc]

/-- The first relator word `relatorWord1` evaluates to `1` in `Gamma`. -/
@[simp, grind =] theorem evalWord_relatorWord1 : evalWord relatorWord1 = 1 := by
  rw [evalWord_def, mk_relatorWord1]
  exact PresentedGroup.one_of_mem (mem_gardamRelators_iff.mpr (Or.inl rfl))

/-- The second relator word `relatorWord2` evaluates to `1` in `Gamma`. -/
@[simp, grind =] theorem evalWord_relatorWord2 : evalWord relatorWord2 = 1 := by
  rw [evalWord_def, mk_relatorWord2]
  exact PresentedGroup.one_of_mem (mem_gardamRelators_iff.mpr (Or.inr rfl))

/-- Free reduction preserves the evaluation of a signed word in `Gamma`. -/
@[simp, grind =] theorem evalWord_reduce (w : List (Fin 2 × Bool)) :
    evalWord (FreeGroup.reduce w) = evalWord w := by
  rw [evalWord_def, FreeGroup.reduce.self, ← evalWord_def]

/-! ### Normal-Closure and Conjugated-Relator Equality Certificate Soundness -/

/-- A signed word evaluates to `1` in `Gamma` if and only if its class in `FreeGroup (Fin 2)` lies
in the normal closure of `gardamRelators`. -/
theorem evalWord_eq_one_iff_mk_mem_normalClosure (w : List (Fin 2 × Bool)) :
    evalWord w = 1 ↔ FreeGroup.mk w ∈ Subgroup.normalClosure gardamRelators := by
  rw [evalWord_def, PresentedGroup.mk_eq_one_iff]

/-- Two signed words evaluate to equal elements of `Gamma` whenever `w · w'⁻¹` lies in the normal
closure of `gardamRelators` inside `FreeGroup (Fin 2)`. -/
theorem evalWord_eq_of_mk_mul_inv_mem_normalClosure {w w' : List (Fin 2 × Bool)}
    (h : FreeGroup.mk w * (FreeGroup.mk w')⁻¹ ∈ Subgroup.normalClosure gardamRelators) :
    evalWord w = evalWord w' := by
  have hone : PresentedGroup.mk gardamRelators (FreeGroup.mk w * (FreeGroup.mk w')⁻¹) = 1 :=
    PresentedGroup.mk_eq_one_iff.mpr h
  rw [map_mul, map_inv, ← evalWord_def, ← evalWord_def] at hone
  exact eq_of_mul_inv_eq_one hone

/-- Every expanded conjugated-relator triple $w r_i^{\pm 1} w^{-1}$ represents an element of the
normal closure of `gardamRelators` in `FreeGroup (Fin 2)`. -/
theorem mk_expandTriple_mem_normalClosure (t : ConjRelTriple) :
    FreeGroup.mk (expandTriple t) ∈ Subgroup.normalClosure gardamRelators := by
  rw [expandTriple_def]
  dsimp only
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  refine Subgroup.normalClosure_normal.conj_mem _ ?_ (FreeGroup.mk t.conjWord)
  have hrel :
      FreeGroup.mk (if t.useRel2 then relatorWord2 else relatorWord1) ∈
        Subgroup.normalClosure gardamRelators := by
    cases t.useRel2
    · change FreeGroup.mk relatorWord1 ∈ Subgroup.normalClosure gardamRelators
      rw [mk_relatorWord1]
      exact Subgroup.subset_normalClosure (mem_gardamRelators_iff.mpr (Or.inl rfl))
    · change FreeGroup.mk relatorWord2 ∈ Subgroup.normalClosure gardamRelators
      rw [mk_relatorWord2]
      exact Subgroup.subset_normalClosure (mem_gardamRelators_iff.mpr (Or.inr rfl))
  cases t.positive
  · change FreeGroup.mk (FreeGroup.invRev _) ∈ Subgroup.normalClosure gardamRelators
    rw [← FreeGroup.inv_mk]
    exact inv_mem hrel
  · exact hrel

/-- Every product of expanded conjugated-relator triples represents an element of the normal
closure of `gardamRelators` in `FreeGroup (Fin 2)`. -/
theorem mk_expandTriples_mem_normalClosure (ts : List ConjRelTriple) :
    FreeGroup.mk (expandTriples ts) ∈ Subgroup.normalClosure gardamRelators := by
  induction ts with
  | nil =>
    rw [expandTriples_nil, ← FreeGroup.one_eq_mk]
    exact one_mem _
  | cons t tl ih =>
    rw [expandTriples_cons, ← FreeGroup.mul_mk]
    exact mul_mem (mk_expandTriple_mem_normalClosure t) ih

/-- Expanding a single conjugated-relator triple yields a word evaluating to `1` in `Gamma`. -/
@[simp, grind =] theorem evalWord_expandTriple (t : ConjRelTriple) :
    evalWord (expandTriple t) = 1 :=
  (evalWord_eq_one_iff_mk_mem_normalClosure (expandTriple t)).mpr
    (mk_expandTriple_mem_normalClosure t)

/-- Expanding any list of conjugated-relator triples yields a word evaluating to `1` in `Gamma`. -/
@[simp, grind =] theorem evalWord_expandTriples (ts : List ConjRelTriple) :
    evalWord (expandTriples ts) = 1 :=
  (evalWord_eq_one_iff_mk_mem_normalClosure (expandTriples ts)).mpr
    (mk_expandTriples_mem_normalClosure ts)

/-- If `w ++ invRev w'` has the same free reduction as `expandTriples ts`, then
`FreeGroup.mk w * (FreeGroup.mk w')⁻¹` belongs to the normal closure of `gardamRelators`. -/
theorem mk_mul_inv_mem_normalClosure_of_reduce_eq {w w' : List (Fin 2 × Bool)}
    {ts : List ConjRelTriple}
    (h : FreeGroup.reduce (w ++ FreeGroup.invRev w') = FreeGroup.reduce (expandTriples ts)) :
    FreeGroup.mk w * (FreeGroup.mk w')⁻¹ ∈ Subgroup.normalClosure gardamRelators := by
  have hmk : FreeGroup.mk (w ++ FreeGroup.invRev w') = FreeGroup.mk (expandTriples ts) :=
    FreeGroup.reduce.exact h
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, hmk]
  exact mk_expandTriples_mem_normalClosure ts

/-- Equality-certificate soundness: if `w ++ invRev w'` freely reduces to the same word as
`expandTriples ts`, then `w` and `w'` evaluate to the same element of `Gamma`. -/
theorem evalWord_eq_of_reduce_eq_expandTriples {w w' : List (Fin 2 × Bool)}
    {ts : List ConjRelTriple}
    (h : FreeGroup.reduce (w ++ FreeGroup.invRev w') = FreeGroup.reduce (expandTriples ts)) :
    evalWord w = evalWord w' :=
  evalWord_eq_of_mk_mul_inv_mem_normalClosure (mk_mul_inv_mem_normalClosure_of_reduce_eq h)

/-- Product-coincidence certificate soundness: if `(u ++ v) ++ invRev (u' ++ v')` freely reduces
to the same word as `expandTriples ts`, then `evalWord u * evalWord v = evalWord u' * evalWord v'`
in `Gamma`. -/
theorem evalWord_mul_eq_of_reduce_eq_expandTriples {u v u' v' : List (Fin 2 × Bool)}
    {ts : List ConjRelTriple}
    (h : FreeGroup.reduce ((u ++ v) ++ FreeGroup.invRev (u' ++ v')) =
      FreeGroup.reduce (expandTriples ts)) :
    evalWord u * evalWord v = evalWord u' * evalWord v' := by
  have heq := evalWord_eq_of_reduce_eq_expandTriples h
  simpa only [evalWord_append] using heq

/-! ### Checker Soundness, Worked Relator Certificate, and Universal $\psi$-Separation -/

/-- Soundness of the Boolean partner-certificate checker `checkOnePartnerCert`: when
`checkOnePartnerCert ia ib c = true` for `ia < 32` and `ib < 28`, the partner indices lie in bounds,
the second coordinates differ in `Gamma`, the pairs `(u, v)` and `(u', v')` are distinct in
`Gamma × Gamma`, and their products coincide in `Gamma`. -/
theorem sound_of_checkOnePartnerCert {ia ib : Nat} (hia : ia < 32) (hib : ib < 28)
    {c : PartnerCert} (hc : checkOnePartnerCert ia ib c = true) :
    ∃ (hpa : c.partnerA < 32) (hpb : c.partnerB < 28),
      evalWord (witnessWordsB[ib]'(by simpa using hib)) ≠
        evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb)) ∧
      (evalWord (witnessWordsA[ia]'(by simpa using hia)),
          evalWord (witnessWordsB[ib]'(by simpa using hib))) ≠
        (evalWord (witnessWordsA[c.partnerA]'(by simpa using hpa)),
          evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb))) ∧
      evalWord (witnessWordsA[ia]'(by simpa using hia)) *
          evalWord (witnessWordsB[ib]'(by simpa using hib)) =
        evalWord (witnessWordsA[c.partnerA]'(by simpa using hpa)) *
          evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb)) := by
  rcases checkOnePartnerCert_eq_true_of_lt hia hib hc with ⟨hpa, hpb, hpsi, hred⟩
  have hvne :
      evalWord (witnessWordsB[ib]'(by simpa using hib)) ≠
        evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb)) :=
    evalWord_ne_of_psiWord_ne hpsi
  exact ⟨hpa, hpb, hvne, fun hp ↦ hvne (congrArg Prod.snd hp),
    evalWord_mul_eq_of_reduce_eq_expandTriples hred⟩

private lemma evalWord_singleton_la : evalWord [la] = a := by rw [la_def, evalWord_a_pos]
private lemma evalWord_singleton_lA : evalWord [lA] = a⁻¹ := by rw [lA_def, evalWord_a_neg]
private lemma evalWord_singleton_lb : evalWord [lb] = b := by rw [lb_def, evalWord_b_pos]
private lemma evalWord_singleton_lB : evalWord [lB] = b⁻¹ := by rw [lB_def, evalWord_b_neg]

/-- The un-conjugated positive first-relator triple `⟨[], false, true⟩` expands directly to
`relatorWord1`. -/
theorem expandTriple_example : expandTriple ⟨[], false, true⟩ = relatorWord1 := by
  rw [expandTriple_def]
  simp

/-- Group-level verification of the worked single-relator product coincidence:
`witnessWordsA[13]` evaluates to $a b a^2$, `witnessWordsB[3]` evaluates to $b^{-1}$,
`witnessWordsA[0]` evaluates to $1$, `witnessWordsB[14]` evaluates to $b^2 a^{-2}$, their products
coincide in `Gamma`, and the two factor pairs are distinct in `Gamma × Gamma`. -/
theorem example_cert_product_coincidence :
    evalWord witnessWordsA[13] = a * b * a ^ 2 ∧
      evalWord witnessWordsB[3] = b⁻¹ ∧
      evalWord witnessWordsA[0] = 1 ∧
      evalWord witnessWordsB[14] = b ^ 2 * (a ^ 2)⁻¹ ∧
      (a * b * a ^ 2) * b⁻¹ = 1 * (b ^ 2 * (a ^ 2)⁻¹) ∧
      (a * b * a ^ 2, b⁻¹) ≠ ((1 : Gamma), b ^ 2 * (a ^ 2)⁻¹) := by
  have hu : evalWord witnessWordsA[13] = a * b * a ^ 2 := by
    rw [show witnessWordsA[13] = [la, lb, la, la] from rfl]
    simp [evalWord_singleton_la, evalWord_singleton_lb, sq, mul_assoc]
  have hv : evalWord witnessWordsB[3] = b⁻¹ := by
    rw [show witnessWordsB[3] = [lB] from rfl, evalWord_singleton_lB]
  have hu' : evalWord witnessWordsA[0] = 1 := by
    rw [show witnessWordsA[0] = [] from rfl, evalWord_nil]
  have hv' : evalWord witnessWordsB[14] = b ^ 2 * (a ^ 2)⁻¹ := by
    rw [show witnessWordsB[14] = [lb, lb, lA, lA] from rfl]
    simp [evalWord_singleton_lb, evalWord_singleton_lA, sq, mul_assoc]
  rcases sound_of_checkOnePartnerCert (by decide) (by decide) checkOnePartnerCert_example with
    ⟨_, _, -, hne, hmul⟩
  dsimp only at hne hmul
  rw [hu, hv, hu', hv'] at hne hmul
  exact ⟨hu, hv, hu', hv', hmul, hne⟩

/-- Across all $896$ indexed entries `(ia, ib)` (`ia < 32`, `ib < 28`), the certificate
`partnerCerts[ia * 28 + ib]?` separates the second factor `witnessWordsB[ib]` from its partner
`witnessWordsB[c.partnerB]` in `Gamma` via the abelianization homomorphism `psi` alone. -/
theorem psi_separates_every_partner_v (ia ib : Nat) (hia : ia < 32) (hib : ib < 28) :
    ∃ (c : PartnerCert) (hpa : c.partnerA < 32) (hpb : c.partnerB < 28),
      partnerCerts[ia * 28 + ib]? = some c ∧
      psi (evalWord (witnessWordsB[ib]'(by simpa using hib))) ≠
        psi (evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb))) ∧
      evalWord (witnessWordsA[ia]'(by simpa using hia)) *
          evalWord (witnessWordsB[ib]'(by simpa using hib)) =
        evalWord (witnessWordsA[c.partnerA]'(by simpa using hpa)) *
          evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb)) := by
  rcases partnerCerts_getElem?_valid ia ib hia hib with ⟨c, hget, hchk⟩
  rcases checkOnePartnerCert_eq_true_of_lt hia hib hchk with ⟨hpa, hpb, hpsi, hred⟩
  refine ⟨c, hpa, hpb, hget, ?_, evalWord_mul_eq_of_reduce_eq_expandTriples hred⟩
  rw [psi_evalWord, psi_evalWord]
  exact fun heq ↦ hpsi (Multiplicative.ofAdd.injective heq)

/-! ### General Partner Criteria for Refuting Unique Products -/

/-- In a cancellative monoid `M`, whenever `u * v = u' * v'`, disequality of the first factors
`u ≠ u'` is equivalent to disequality of the second factors `v ≠ v'`. -/
theorem left_ne_iff_right_ne_of_mul_eq {M : Type*} [CancelMonoid M] {u v u' v' : M}
    (h : u * v = u' * v') : u ≠ u' ↔ v ≠ v' := by
  refine not_iff_not.mpr ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · subst hu
    exact mul_left_cancel h
  · subst hv
    exact mul_right_cancel h

/-- In a cancellative monoid `M`, whenever `u * v = u' * v'`, disequality of the ordered pairs
`(u, v) ≠ (u', v')` is equivalent to `v ≠ v'`. -/
theorem pair_ne_iff_right_ne_of_mul_eq {M : Type*} [CancelMonoid M] {u v u' v' : M}
    (h : u * v = u' * v') : (u, v) ≠ (u', v') ↔ v ≠ v' := by
  refine ⟨fun hp hv ↦ ?_, fun hv hp ↦ hv (congrArg Prod.snd hp)⟩
  subst hv
  exact hp (Prod.ext (mul_right_cancel h) rfl)

/-- If every pair `(u, v) ∈ A × B` admits a distinct pair `(u', v') ∈ A × B` with the same product
`u * v = u' * v'`, then no pair `(a0, b0) ∈ A × B` satisfies `UniqueMul A B a0 b0`. -/
theorem not_uniqueMul_of_forall_exists_partner {G : Type*} [Mul G] {A B : Finset G}
    (hpartner : ∀ u ∈ A, ∀ v ∈ B, ∃ u' ∈ A, ∃ v' ∈ B, (u, v) ≠ (u', v') ∧ u * v = u' * v') :
    ∀ a0 ∈ A, ∀ b0 ∈ B, ¬ UniqueMul A B a0 b0 := by
  intro a0 ha0 b0 hb0 hum
  obtain ⟨u', hu', v', hv', hne, hmul⟩ := hpartner a0 ha0 b0 hb0
  rcases hum hu' hv' hmul.symm with ⟨rfl, rfl⟩
  exact hne rfl

/-- If `G` contains nonempty finite subsets `A, B : Finset G` in which every product `u * v`
coincides with the product of a distinct pair `(u', v') ∈ A × B`, then `G` does not satisfy
`UniqueProds G`. -/
theorem not_uniqueProds_of_forall_exists_partner {G : Type*} [Mul G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hpartner : ∀ u ∈ A, ∀ v ∈ B, ∃ u' ∈ A, ∃ v' ∈ B, (u, v) ≠ (u', v') ∧ u * v = u' * v') :
    ¬ UniqueProds G := by
  intro hup
  obtain ⟨a0, ha0, b0, hb0, hum⟩ := hup.uniqueMul_of_nonempty hA hB
  exact not_uniqueMul_of_forall_exists_partner hpartner a0 ha0 b0 hb0 hum

/-- List-indexed criterion for refuting `UniqueProds G`: if `LA` and `LB` are nonempty lists in `G`
such that every `u ∈ LA` and `v ∈ LB` admit `u' ∈ LA` and `v' ∈ LB` with `(u, v) ≠ (u', v')` and
`u * v = u' * v'`, then `¬ UniqueProds G`, without assuming that `LA` or `LB` has pairwise
distinct elements or that `G` has decidable equality. -/
theorem not_uniqueProds_of_nonempty_lists_exists_partner {G : Type*} [Mul G] {LA LB : List G}
    (hLA : LA ≠ []) (hLB : LB ≠ [])
    (hpartner : ∀ u ∈ LA, ∀ v ∈ LB, ∃ u' ∈ LA, ∃ v' ∈ LB, (u, v) ≠ (u', v') ∧ u * v = u' * v') :
    ¬ UniqueProds G := by
  classical
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil LA hLA
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil LB hLB
  have hA : LA.toFinset.Nonempty := ⟨u0, List.mem_toFinset.mpr hu0⟩
  have hB : LB.toFinset.Nonempty := ⟨v0, List.mem_toFinset.mpr hv0⟩
  refine not_uniqueProds_of_forall_exists_partner hA hB fun u hu v hv ↦ ?_
  obtain ⟨u', hu', v', hv', hne, hmul⟩ :=
    hpartner u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
  exact ⟨u', List.mem_toFinset.mpr hu', v', List.mem_toFinset.mpr hv', hne, hmul⟩

/-! ### Failure of Unique Products in Gardam's Group $\Gamma$ -/

/-- Every pair of elements in the evaluated witness lists `witnessWordsA.map evalWord` and
`witnessWordsB.map evalWord` has a distinct partner pair with the same product in `Gamma`
(certified using `psi` alone, independently of `phi` and pairwise distinctness). -/
theorem forall_map_evalWord_exists_partner :
    ∀ u ∈ witnessWordsA.map evalWord, ∀ v ∈ witnessWordsB.map evalWord,
      ∃ u' ∈ witnessWordsA.map evalWord, ∃ v' ∈ witnessWordsB.map evalWord,
        (u, v) ≠ (u', v') ∧ u * v = u' * v' := by
  intro u hu v hv
  rcases List.mem_map.mp hu with ⟨wu, hwu, rfl⟩
  rcases List.mem_map.mp hv with ⟨wv, hwv, rfl⟩
  rcases List.mem_iff_getElem.mp hwu with ⟨ia, hiaA, rfl⟩
  rcases List.mem_iff_getElem.mp hwv with ⟨ib, hibB, rfl⟩
  have hia : ia < 32 := by simpa using hiaA
  have hib : ib < 28 := by simpa using hibB
  rcases partnerCerts_getElem?_valid ia ib hia hib with ⟨c, -, hchk⟩
  rcases sound_of_checkOnePartnerCert hia hib hchk with ⟨hpa, hpb, -, hne, hmul⟩
  exact ⟨evalWord (witnessWordsA[c.partnerA]'(by simpa using hpa)),
    List.mem_map_of_mem (List.getElem_mem _),
    evalWord (witnessWordsB[c.partnerB]'(by simpa using hpb)),
    List.mem_map_of_mem (List.getElem_mem _), hne, hmul⟩

/-- Every pair `(u, v)` in `witnessSetA × witnessSetB` admits a distinct pair `(u', v')` in
`witnessSetA × witnessSetB` with `u * v = u' * v'` in `Gamma`. -/
theorem forall_witnessSets_exists_partner :
    ∀ u ∈ witnessSetA, ∀ v ∈ witnessSetB,
      ∃ u' ∈ witnessSetA, ∃ v' ∈ witnessSetB, (u, v) ≠ (u', v') ∧ u * v = u' * v' := by
  intro u hu v hv
  rw [mem_witnessSetA_iff] at hu
  rw [mem_witnessSetB_iff] at hv
  obtain ⟨u', hu', v', hv', hne, hmul⟩ := forall_map_evalWord_exists_partner u hu v hv
  exact ⟨u', (mem_witnessSetA_iff u').mpr hu', v', (mem_witnessSetB_iff v').mpr hv', hne, hmul⟩

/-- No pair `(a0, b0)` in `witnessSetA × witnessSetB` has a uniquely represented product in
`witnessSetA * witnessSetB`. -/
theorem not_uniqueMul_witnessSets :
    ∀ a0 ∈ witnessSetA, ∀ b0 ∈ witnessSetB, ¬ UniqueMul witnessSetA witnessSetB a0 b0 :=
  not_uniqueMul_of_forall_exists_partner forall_witnessSets_exists_partner

/-- Explicit finite witness subsets $A, B \subseteq \Gamma$ of cardinalities $|A| = 32$ and
$|B| = 28$ in which no product is uniquely represented. -/
theorem exists_nonUniqueProduct_witness_gamma :
    ∃ A B : Finset Gamma,
      A.card = 32 ∧ B.card = 28 ∧ A.Nonempty ∧ B.Nonempty ∧
        ∀ a0 ∈ A, ∀ b0 ∈ B, ¬ UniqueMul A B a0 b0 :=
  ⟨witnessSetA, witnessSetB, card_witnessSetA, card_witnessSetB,
    witnessSetA_nonempty, witnessSetB_nonempty, not_uniqueMul_witnessSets⟩

/-- Gardam's $\tilde{A}_2$ lattice
$\Gamma = \langle a, b \mid a b a^2 b^{-1} a^2 b^{-2},\; a b^3 a b^4 a^{-1} b \rangle$
does not have the unique-product property. -/
theorem gamma_not_uniqueProds : ¬ UniqueProds Gamma :=
  not_uniqueProds_of_forall_exists_partner witnessSetA_nonempty witnessSetB_nonempty
    forall_witnessSets_exists_partner

end Papers.arxiv_2609_22380

end
