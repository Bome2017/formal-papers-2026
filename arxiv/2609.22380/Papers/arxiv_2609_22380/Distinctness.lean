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

public import Papers.arxiv_2609_22380.Presentation
public import Papers.arxiv_2609_22380.WitnessData

/-!
# Homomorphism Disequality Soundness and Pairwise Distinct Witness Sets in $\Gamma$

This module bridges the group homomorphisms
$\psi : \Gamma \to \mathrm{Multiplicative}(\mathrm{ZMod}\ 42)$ and
$\varphi : \Gamma \to \mathrm{Perm}(\mathrm{Fin}\ 4)$ on Gardam's $\tilde{A}_2$ lattice $\Gamma$
(`arXiv:2609.22380v1`) with their word-level evaluators `psiWord` and `phiWord`, proves the
soundness of finite-quotient disequality certificates in $\Gamma$, establishes pairwise
distinctness of the $32$-word and $28$-word witness lists in $\Gamma$, constructs the finite
witness subsets $A, B \subseteq \Gamma$ of cardinalities $|A| = 32$ and $|B| = 28$ without
requiring decidable equality on $\Gamma$, and verifies at the group level both the separation
counts of $\psi$ and the explicit group expressions and $\varphi$-separation of the six pairs in
$A$ unseparated by $\psi$.

## Main declarations

- `Papers.arxiv_2609_22380.psi_evalWord`, `Papers.arxiv_2609_22380.toAdd_psi_evalWord`,
  `Papers.arxiv_2609_22380.phi_evalWord`: compatibility of the group homomorphisms `psi` and `phi`
  with word evaluation `evalWord`, `psiWord`, and `phiWord`.
- `Papers.arxiv_2609_22380.ne_of_hom_ne`, `Papers.arxiv_2609_22380.evalWord_ne_of_psiWord_ne`,
  `Papers.arxiv_2609_22380.evalWord_ne_of_phiWord_ne`: soundness of homomorphism-based disequality
  certificates in $\Gamma$.
- `Papers.arxiv_2609_22380.nodup_map_evalWord_witnessWordsA`,
  `Papers.arxiv_2609_22380.nodup_map_evalWord_witnessWordsB`,
  `Papers.arxiv_2609_22380.evalWord_witnessWordsA_ne_of_ne`,
  `Papers.arxiv_2609_22380.evalWord_witnessWordsB_ne_of_ne`: pairwise distinctness of all $32$
  elements of $A$ and all $28$ elements of $B$ in $\Gamma$.
- `Papers.arxiv_2609_22380.witnessSetA`, `Papers.arxiv_2609_22380.witnessSetB`,
  `Papers.arxiv_2609_22380.mem_witnessSetA_iff`, `Papers.arxiv_2609_22380.mem_witnessSetB_iff`,
  `Papers.arxiv_2609_22380.mem_witnessSetA_iff_exists_lt`,
  `Papers.arxiv_2609_22380.mem_witnessSetB_iff_exists_lt`,
  `Papers.arxiv_2609_22380.card_witnessSetA`, `Papers.arxiv_2609_22380.card_witnessSetB`,
  `Papers.arxiv_2609_22380.witnessSetA_nonempty`, `Papers.arxiv_2609_22380.witnessSetB_nonempty`,
  `card_product_witnessSets`: constructive finite subsets $A, B \subseteq \Gamma$
  with $|A| = 32$, $|B| = 28$, and $|A \times B| = 896$.
- `Papers.arxiv_2609_22380.psi_witnessWordsB_ne_of_ne`,
  `Papers.arxiv_2609_22380.psi_witnessWordsA_eq_iff`,
  `Papers.arxiv_2609_22380.phi_witnessWordsA_ne_of_psi_eq`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_7_15`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_11_28`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_12_23`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_13_27`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_17_21`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_18_19`: group-level separation statistics for
  $\psi$ and explicit verification of the six exceptional pairs in $A$ separated by $\varphi$.

## Source correspondence

- Section 2.3 (`\label{sec:whatcert}`) and Section 3.2 (`\label{sec:distcerts}`): homomorphism
  disequality principle `Papers.arxiv_2609_22380.ne_of_hom_ne` and word-level specializations
  `Papers.arxiv_2609_22380.psi_evalWord`, `Papers.arxiv_2609_22380.toAdd_psi_evalWord`,
  `Papers.arxiv_2609_22380.phi_evalWord`, `Papers.arxiv_2609_22380.evalWord_ne_of_psiWord_ne`,
  `Papers.arxiv_2609_22380.evalWord_ne_of_phiWord_ne`.
- Section 3.2 (`\label{sec:distcerts}`), Section 4 (`\label{sec:lean}`), Section 6
  (`\label{sec:results}`, `\label{tab:summary}`), and Appendix A (`\label{app:witness}`):
  pairwise distinctness and witness subset cardinalities
  `Papers.arxiv_2609_22380.nodup_map_evalWord_witnessWordsA`,
  `Papers.arxiv_2609_22380.nodup_map_evalWord_witnessWordsB`,
  `Papers.arxiv_2609_22380.witnessSetA`, `Papers.arxiv_2609_22380.witnessSetB`,
  `Papers.arxiv_2609_22380.card_witnessSetA`, `Papers.arxiv_2609_22380.card_witnessSetB`,
  `Papers.arxiv_2609_22380.witnessSetA_nonempty`, `Papers.arxiv_2609_22380.witnessSetB_nonempty`,
  `Papers.arxiv_2609_22380.card_product_witnessSets`.
- Section 3.2 (`\label{sec:distcerts}`, displayed six unseparated pairs) and Table 1
  (`\label{tab:summary}`): `Papers.arxiv_2609_22380.psi_witnessWordsB_ne_of_ne`,
  `Papers.arxiv_2609_22380.psi_witnessWordsA_eq_iff`,
  `Papers.arxiv_2609_22380.phi_witnessWordsA_ne_of_psi_eq`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_7_15`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_11_28`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_12_23`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_13_27`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_17_21`,
  `Papers.arxiv_2609_22380.psi_unseparated_pair_18_19`.

-/

public section

namespace Papers.arxiv_2609_22380

/-! ### Homomorphism–Word Evaluation Bridges (`psi` and `phi`) -/

private lemma psi_evalWord_singleton (p : Fin 2 × Bool) :
    psi (evalWord [p]) = Multiplicative.ofAdd (psiLetter p) := by
  rcases p with ⟨i, s⟩
  fin_cases i <;> cases s <;> simp [← ofAdd_neg]

/-- Evaluating `psi` on `evalWord w` in `Gamma` agrees with `Multiplicative.ofAdd (psiWord w)`. -/
@[simp, grind =] theorem psi_evalWord (w : List (Fin 2 × Bool)) :
    psi (evalWord w) = Multiplicative.ofAdd (psiWord w) := by
  induction w with
  | nil => simp
  | cons p tl ih =>
    rw [evalWord_cons, map_mul, psi_evalWord_singleton, ih, psiWord_cons, ofAdd_add]

/-- Additive projection of `psi (evalWord w)` in `ZMod 42` equals `psiWord w`. -/
@[grind =] theorem toAdd_psi_evalWord (w : List (Fin 2 × Bool)) :
    Multiplicative.toAdd (psi (evalWord w)) = psiWord w := by
  rw [psi_evalWord, toAdd_ofAdd]

private lemma phi_evalWord_singleton (p : Fin 2 × Bool) :
    phi (evalWord [p]) = phiLetter p := by
  rcases p with ⟨i, s⟩
  fin_cases i <;> cases s <;> simp [permA_def, permB_def]

/-- Evaluating `phi` on `evalWord w` in `Gamma` agrees with `phiWord w` in
`Equiv.Perm (Fin 4)`. -/
@[simp, grind =] theorem phi_evalWord (w : List (Fin 2 × Bool)) :
    phi (evalWord w) = phiWord w := by
  induction w with
  | nil => simp
  | cons p tl ih =>
    rw [evalWord_cons, map_mul, phi_evalWord_singleton, ih, phiWord_cons]

/-! ### Homomorphism Disequality Soundness -/

/-- If a group homomorphism separates the images of two group elements, then the elements
themselves are distinct. -/
theorem ne_of_hom_ne {G H : Type*} [Group G] [Group H] (θ : G →* H) {x y : G}
    (h : θ x ≠ θ y) : x ≠ y :=
  fun hxy ↦ h (congrArg θ hxy)

/-- Two signed words with distinct `psiWord` images in `ZMod 42` evaluate to distinct elements of
`Gamma`. -/
theorem evalWord_ne_of_psiWord_ne {u v : List (Fin 2 × Bool)}
    (h : psiWord u ≠ psiWord v) : evalWord u ≠ evalWord v :=
  ne_of_hom_ne psi fun hpsi ↦ h (Multiplicative.ofAdd.injective (by simpa using hpsi))

/-- Two signed words with distinct `phiWord` images in `Equiv.Perm (Fin 4)` evaluate to distinct
elements of `Gamma`. -/
theorem evalWord_ne_of_phiWord_ne {u v : List (Fin 2 × Bool)}
    (h : phiWord u ≠ phiWord v) : evalWord u ≠ evalWord v :=
  ne_of_hom_ne phi (by simpa using h)

/-! ### Pairwise Distinctness and Constructive Witness `Finset`s in `Gamma` -/

/-- The $32$ words of `witnessWordsA` evaluate to pairwise distinct elements of `Gamma`. -/
theorem nodup_map_evalWord_witnessWordsA : (witnessWordsA.map evalWord).Nodup :=
  witnessWordsA_pairwise_separated.map evalWord fun _ _ huv ↦
    huv.elim evalWord_ne_of_psiWord_ne evalWord_ne_of_phiWord_ne

/-- The $28$ words of `witnessWordsB` evaluate to pairwise distinct elements of `Gamma`. -/
theorem nodup_map_evalWord_witnessWordsB : (witnessWordsB.map evalWord).Nodup :=
  witnessWordsB_pairwise_psiWord_ne.map evalWord fun _ _ ↦ evalWord_ne_of_psiWord_ne

/-- Distinct indices `i ≠ j` below `32` yield distinct group elements
`evalWord witnessWordsA[i] ≠ evalWord witnessWordsA[j]` in `Gamma`. -/
theorem evalWord_witnessWordsA_ne_of_ne {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i ≠ j) :
    evalWord (witnessWordsA[i]'(by simpa using hi)) ≠
      evalWord (witnessWordsA[j]'(by simpa using hj)) := by
  intro heq
  have hget :
      (witnessWordsA.map evalWord)[i]'(by simpa using hi) =
        (witnessWordsA.map evalWord)[j]'(by simpa using hj) := by
    simpa using heq
  exact hij (( nodup_map_evalWord_witnessWordsA.getElem_inj_iff
    (hi := by simpa using hi) (hj := by simpa using hj) ).mp hget)

/-- Distinct indices `i ≠ j` below `28` yield distinct group elements
`evalWord witnessWordsB[i] ≠ evalWord witnessWordsB[j]` in `Gamma`. -/
theorem evalWord_witnessWordsB_ne_of_ne {i j : Nat} (hi : i < 28) (hj : j < 28) (hij : i ≠ j) :
    evalWord (witnessWordsB[i]'(by simpa using hi)) ≠
      evalWord (witnessWordsB[j]'(by simpa using hj)) := by
  intro heq
  have hget :
      (witnessWordsB.map evalWord)[i]'(by simpa using hi) =
        (witnessWordsB.map evalWord)[j]'(by simpa using hj) := by
    simpa using heq
  exact hij (( nodup_map_evalWord_witnessWordsB.getElem_inj_iff
    (hi := by simpa using hi) (hj := by simpa using hj) ).mp hget)

/-- The $32$-element witness subset $A \subseteq \Gamma$, constructed from the duplicate-free list
`witnessWordsA.map evalWord` without requiring decidable equality on `Gamma`. -/
@[expose] def witnessSetA : Finset Gamma :=
  ⟨Multiset.ofList (witnessWordsA.map evalWord),
    Multiset.coe_nodup.mpr nodup_map_evalWord_witnessWordsA⟩

/-- Unfolding equation for `witnessSetA`. -/
theorem witnessSetA_def :
    witnessSetA =
      ⟨Multiset.ofList (witnessWordsA.map evalWord),
        Multiset.coe_nodup.mpr nodup_map_evalWord_witnessWordsA⟩ := rfl

/-- The $28$-element witness subset $B \subseteq \Gamma$, constructed from the duplicate-free list
`witnessWordsB.map evalWord` without requiring decidable equality on `Gamma`. -/
@[expose] def witnessSetB : Finset Gamma :=
  ⟨Multiset.ofList (witnessWordsB.map evalWord),
    Multiset.coe_nodup.mpr nodup_map_evalWord_witnessWordsB⟩

/-- Unfolding equation for `witnessSetB`. -/
theorem witnessSetB_def :
    witnessSetB =
      ⟨Multiset.ofList (witnessWordsB.map evalWord),
        Multiset.coe_nodup.mpr nodup_map_evalWord_witnessWordsB⟩ := rfl

/-- Membership characterization for `witnessSetA` via `witnessWordsA.map evalWord`. -/
@[simp, grind =] theorem mem_witnessSetA_iff (x : Gamma) :
    x ∈ witnessSetA ↔ x ∈ witnessWordsA.map evalWord := by
  simp [witnessSetA_def]

/-- Membership characterization for `witnessSetB` via `witnessWordsB.map evalWord`. -/
@[simp, grind =] theorem mem_witnessSetB_iff (x : Gamma) :
    x ∈ witnessSetB ↔ x ∈ witnessWordsB.map evalWord := by
  simp [witnessSetB_def]

/-- Every indexed word `witnessWordsA[i]` (`i < 32`) evaluates to an element of `witnessSetA`. -/
theorem evalWord_witnessWordsA_mem {i : Nat} (hi : i < 32) :
    evalWord (witnessWordsA[i]'(by simpa using hi)) ∈ witnessSetA := by
  rw [mem_witnessSetA_iff]
  exact List.mem_map_of_mem (List.getElem_mem _)

/-- Every indexed word `witnessWordsB[j]` (`j < 28`) evaluates to an element of `witnessSetB`. -/
theorem evalWord_witnessWordsB_mem {j : Nat} (hj : j < 28) :
    evalWord (witnessWordsB[j]'(by simpa using hj)) ∈ witnessSetB := by
  rw [mem_witnessSetB_iff]
  exact List.mem_map_of_mem (List.getElem_mem _)

/-- An element `x : Gamma` belongs to `witnessSetA` if and only if it is the evaluation of
`witnessWordsA[i]` for some index `i < 32`. -/
theorem mem_witnessSetA_iff_exists_lt (x : Gamma) :
    x ∈ witnessSetA ↔
      ∃ (i : Nat) (hi : i < 32), evalWord (witnessWordsA[i]'(by simpa using hi)) = x := by
  constructor
  · rw [mem_witnessSetA_iff, List.mem_map]
    rintro ⟨w, hw, rfl⟩
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact evalWord_witnessWordsA_mem hi

/-- An element `y : Gamma` belongs to `witnessSetB` if and only if it is the evaluation of
`witnessWordsB[j]` for some index `j < 28`. -/
theorem mem_witnessSetB_iff_exists_lt (y : Gamma) :
    y ∈ witnessSetB ↔
      ∃ (j : Nat) (hj : j < 28), evalWord (witnessWordsB[j]'(by simpa using hj)) = y := by
  constructor
  · rw [mem_witnessSetB_iff, List.mem_map]
    rintro ⟨w, hw, rfl⟩
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    exact ⟨j, by simpa using hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact evalWord_witnessWordsB_mem hj

/-- The witness set `witnessSetA` has cardinality $32$. -/
@[simp, grind =] theorem card_witnessSetA : witnessSetA.card = 32 := by
  simp [witnessSetA_def]

/-- The witness set `witnessSetB` has cardinality $28$. -/
@[simp, grind =] theorem card_witnessSetB : witnessSetB.card = 28 := by
  simp [witnessSetB_def]

/-- The identity element `1 : Gamma` belongs to `witnessSetA` (represented by
`witnessWordsA[0]`). -/
theorem one_mem_witnessSetA : (1 : Gamma) ∈ witnessSetA := by
  have h0 : witnessWordsA[0] = [] := rfl
  simpa [h0] using evalWord_witnessWordsA_mem (i := 0) (by decide)

/-- The witness set `witnessSetA` is nonempty. -/
theorem witnessSetA_nonempty : witnessSetA.Nonempty :=
  ⟨1, one_mem_witnessSetA⟩

/-- The identity element `1 : Gamma` belongs to `witnessSetB` (represented by
`witnessWordsB[0]`). -/
theorem one_mem_witnessSetB : (1 : Gamma) ∈ witnessSetB := by
  have h0 : witnessWordsB[0] = [] := rfl
  simpa [h0] using evalWord_witnessWordsB_mem (j := 0) (by decide)

/-- The witness set `witnessSetB` is nonempty. -/
theorem witnessSetB_nonempty : witnessSetB.Nonempty :=
  ⟨1, one_mem_witnessSetB⟩

/-- The Cartesian product `witnessSetA ×ˢ witnessSetB` has cardinality $32 \cdot 28 = 896$. -/
@[grind =] theorem card_product_witnessSets :
    (witnessSetA ×ˢ witnessSetB).card = 896 := by
  simp

/-! ### Group-Level Separation Statistics and the Six Exceptional Pairs in $A$ -/

/-- All $\binom{28}{2} = 378$ pairs of distinct indices in `witnessWordsB` are separated in
`Multiplicative (ZMod 42)` by the group homomorphism `psi`. -/
theorem psi_witnessWordsB_ne_of_ne {i j : Nat} (hi : i < 28) (hj : j < 28) (hij : i ≠ j) :
    psi (evalWord (witnessWordsB[i]'(by simpa using hi))) ≠
      psi (evalWord (witnessWordsB[j]'(by simpa using hj))) := by
  intro heq
  apply witnessWordsB_psiWord_ne hi hj hij
  exact Multiplicative.ofAdd.injective (by simpa using heq)

/-- Among ordered index pairs `0 ≤ i < j < 32` in `witnessWordsA`, the group homomorphism `psi`
assigns equal images if and only if `(i, j)` is one of the six exceptional pairs `(7, 15)`,
`(11, 28)`, `(12, 23)`, `(13, 27)`, `(17, 21)`, or `(18, 19)`. -/
theorem psi_witnessWordsA_eq_iff {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i < j) :
    psi (evalWord (witnessWordsA[i]'(by simpa using hi))) =
        psi (evalWord (witnessWordsA[j]'(by simpa using hj))) ↔
      (i, j) ∈ [(7, 15), (11, 28), (12, 23), (13, 27), (17, 21), (18, 19)] := by
  rw [psi_evalWord, psi_evalWord, Multiplicative.ofAdd.injective.eq_iff]
  exact psiWord_witnessWordsA_eq_iff hi hj hij

/-- Every ordered index pair `0 ≤ i < j < 32` in `witnessWordsA` unseparated by `psi` is separated
by the alternating-group homomorphism `phi`. -/
theorem phi_witnessWordsA_ne_of_psi_eq {i j : Nat} (hi : i < 32) (hj : j < 32) (hij : i < j)
    (hpsi : psi (evalWord (witnessWordsA[i]'(by simpa using hi))) =
      psi (evalWord (witnessWordsA[j]'(by simpa using hj)))) :
    phi (evalWord (witnessWordsA[i]'(by simpa using hi))) ≠
      phi (evalWord (witnessWordsA[j]'(by simpa using hj))) := by
  rcases witnessWordsA_separated_of_lt hi hj hij with hpsi_ne | hphi_ne
  · exact False.elim (hpsi_ne (Multiplicative.ofAdd.injective (by simpa using hpsi)))
  · simpa using hphi_ne

private lemma evalWord_singleton_la : evalWord [la] = a := by rw [la_def, evalWord_a_pos]
private lemma evalWord_singleton_lA : evalWord [lA] = a⁻¹ := by rw [lA_def, evalWord_a_neg]
private lemma evalWord_singleton_lb : evalWord [lb] = b := by rw [lb_def, evalWord_b_pos]
private lemma evalWord_singleton_lB : evalWord [lB] = b⁻¹ := by rw [lB_def, evalWord_b_neg]

private lemma psi_unseparated_pair_aux {i j : Nat} (hi : i < 32) (hj : j < 32) {x y : Gamma}
    (hx : evalWord (witnessWordsA[i]'(by simpa using hi)) = x)
    (hy : evalWord (witnessWordsA[j]'(by simpa using hj)) = y)
    (hpsi : psiWord (witnessWordsA[i]'(by simpa using hi)) =
      psiWord (witnessWordsA[j]'(by simpa using hj)))
    (hphi : phiWord (witnessWordsA[i]'(by simpa using hi)) ≠
      phiWord (witnessWordsA[j]'(by simpa using hj))) :
    evalWord (witnessWordsA[i]'(by simpa using hi)) = x ∧
      evalWord (witnessWordsA[j]'(by simpa using hj)) = y ∧
      psi x = psi y ∧
      phi x ≠ phi y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [← hx, ← hy, psi_evalWord, psi_evalWord, hpsi]
  · rw [← hx, ← hy, phi_evalWord, phi_evalWord]
    exact hphi

/-- First `psi`-unseparated pair `(7, 15)` in `witnessWordsA`: the words evaluate to $b^2$ and
$a b^2 a^{-1}$ in `Gamma`, share the same `psi` image, and are separated by `phi`. -/
theorem psi_unseparated_pair_7_15 :
    evalWord witnessWordsA[7] = b ^ 2 ∧
      evalWord witnessWordsA[15] = a * b ^ 2 * a⁻¹ ∧
      psi (b ^ 2) = psi (a * b ^ 2 * a⁻¹) ∧
      phi (b ^ 2) ≠ phi (a * b ^ 2 * a⁻¹) :=
  psi_unseparated_pair_aux (i := 7) (j := 15) (by decide) (by decide)
    (by rw [show witnessWordsA[7] = [lb, lb] from rfl]; simp [evalWord_singleton_lb, sq])
    (by
      rw [show witnessWordsA[15] = [la, lb, lb, lA] from rfl]
      simp [evalWord_singleton_la, evalWord_singleton_lb, evalWord_singleton_lA, sq, mul_assoc])
    rfl (by decide)

/-- Second `psi`-unseparated pair `(11, 28)` in `witnessWordsA`: the words evaluate to
$a^{-1} b a^{-1}$ and $b^2 a^{-2} b^{-1}$ in `Gamma`, share the same `psi` image, and are separated
by `phi`. -/
theorem psi_unseparated_pair_11_28 :
    evalWord witnessWordsA[11] = a⁻¹ * b * a⁻¹ ∧
      evalWord witnessWordsA[28] = b ^ 2 * (a ^ 2)⁻¹ * b⁻¹ ∧
      psi (a⁻¹ * b * a⁻¹) = psi (b ^ 2 * (a ^ 2)⁻¹ * b⁻¹) ∧
      phi (a⁻¹ * b * a⁻¹) ≠ phi (b ^ 2 * (a ^ 2)⁻¹ * b⁻¹) :=
  psi_unseparated_pair_aux (i := 11) (j := 28) (by decide) (by decide)
    (by
      rw [show witnessWordsA[11] = [lA, lb, lA] from rfl]
      simp [evalWord_singleton_lA, evalWord_singleton_lb, mul_assoc])
    (by
      rw [show witnessWordsA[28] = [lb, lb, lA, lA, lB] from rfl]
      simp [evalWord_singleton_lb, evalWord_singleton_lA, evalWord_singleton_lB, sq, mul_assoc])
    rfl (by decide)

/-- Third `psi`-unseparated pair `(12, 23)` in `witnessWordsA`: the words evaluate to $a^{-1} b^2$
and $a b^2 a^{-2}$ in `Gamma`, share the same `psi` image, and are separated by `phi`. -/
theorem psi_unseparated_pair_12_23 :
    evalWord witnessWordsA[12] = a⁻¹ * b ^ 2 ∧
      evalWord witnessWordsA[23] = a * b ^ 2 * (a ^ 2)⁻¹ ∧
      psi (a⁻¹ * b ^ 2) = psi (a * b ^ 2 * (a ^ 2)⁻¹) ∧
      phi (a⁻¹ * b ^ 2) ≠ phi (a * b ^ 2 * (a ^ 2)⁻¹) :=
  psi_unseparated_pair_aux (i := 12) (j := 23) (by decide) (by decide)
    (by
      rw [show witnessWordsA[12] = [lA, lb, lb] from rfl]
      simp [evalWord_singleton_lA, evalWord_singleton_lb, sq])
    (by
      rw [show witnessWordsA[23] = [la, lb, lb, lA, lA] from rfl]
      simp [evalWord_singleton_la, evalWord_singleton_lb, evalWord_singleton_lA, sq, mul_assoc])
    rfl (by decide)

/-- Fourth `psi`-unseparated pair `(13, 27)` in `witnessWordsA`: the words evaluate to $a b a^2$
and $a^{-1} b a^{-1} b^2$ in `Gamma`, share the same `psi` image, and are separated by `phi`. -/
theorem psi_unseparated_pair_13_27 :
    evalWord witnessWordsA[13] = a * b * a ^ 2 ∧
      evalWord witnessWordsA[27] = a⁻¹ * b * a⁻¹ * b ^ 2 ∧
      psi (a * b * a ^ 2) = psi (a⁻¹ * b * a⁻¹ * b ^ 2) ∧
      phi (a * b * a ^ 2) ≠ phi (a⁻¹ * b * a⁻¹ * b ^ 2) :=
  psi_unseparated_pair_aux (i := 13) (j := 27) (by decide) (by decide)
    (by
      rw [show witnessWordsA[13] = [la, lb, la, la] from rfl]
      simp [evalWord_singleton_la, evalWord_singleton_lb, sq, mul_assoc])
    (by
      rw [show witnessWordsA[27] = [lA, lb, lA, lb, lb] from rfl]
      simp [evalWord_singleton_lA, evalWord_singleton_lb, sq, mul_assoc])
    rfl (by decide)

/-- Fifth `psi`-unseparated pair `(17, 21)` in `witnessWordsA`: the words evaluate to
$a^{-1} b a^{-1} b$ and $b^2 a^{-2}$ in `Gamma`, share the same `psi` image, and are separated by
`phi`. -/
theorem psi_unseparated_pair_17_21 :
    evalWord witnessWordsA[17] = a⁻¹ * b * a⁻¹ * b ∧
      evalWord witnessWordsA[21] = b ^ 2 * (a ^ 2)⁻¹ ∧
      psi (a⁻¹ * b * a⁻¹ * b) = psi (b ^ 2 * (a ^ 2)⁻¹) ∧
      phi (a⁻¹ * b * a⁻¹ * b) ≠ phi (b ^ 2 * (a ^ 2)⁻¹) :=
  psi_unseparated_pair_aux (i := 17) (j := 21) (by decide) (by decide)
    (by
      rw [show witnessWordsA[17] = [lA, lb, lA, lb] from rfl]
      simp [evalWord_singleton_lA, evalWord_singleton_lb, mul_assoc])
    (by
      rw [show witnessWordsA[21] = [lb, lb, lA, lA] from rfl]
      simp [evalWord_singleton_lb, evalWord_singleton_lA, sq, mul_assoc])
    rfl (by decide)

/-- Sixth `psi`-unseparated pair `(18, 19)` in `witnessWordsA`: the words evaluate to $a^{-1} b^3$
and $a^2 b a^2$ in `Gamma`, share the same `psi` image, and are separated by `phi`. -/
theorem psi_unseparated_pair_18_19 :
    evalWord witnessWordsA[18] = a⁻¹ * b ^ 3 ∧
      evalWord witnessWordsA[19] = a ^ 2 * b * a ^ 2 ∧
      psi (a⁻¹ * b ^ 3) = psi (a ^ 2 * b * a ^ 2) ∧
      phi (a⁻¹ * b ^ 3) ≠ phi (a ^ 2 * b * a ^ 2) :=
  psi_unseparated_pair_aux (i := 18) (j := 19) (by decide) (by decide)
    (by
      rw [show witnessWordsA[18] = [lA, lb, lb, lb] from rfl]
      simp [evalWord_singleton_lA, evalWord_singleton_lb, pow_three])
    (by
      rw [show witnessWordsA[19] = [la, la, lb, la, la] from rfl]
      simp [evalWord_singleton_la, evalWord_singleton_lb, sq, mul_assoc])
    rfl (by decide)

end Papers.arxiv_2609_22380

end
