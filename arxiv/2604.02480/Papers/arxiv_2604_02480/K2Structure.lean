module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.IndepSupportSpace

/-!
# The Case `k = 2`: Explicit Triple Relations and Sparse Interaction Structure

Formalization of Section 5 (`lines 527–686`) of Pragnya Das, *Piecewise Linear Functions and Neural
Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), developing:

1. The explicit `n = 3, k = 2` discriminantal example (`lines 531–577`).
2. General triple circuit relations (`\label{lem:triple}`, `lines 587–605`) for arbitrary
   `F ∈ unifCircuitSpace n 2`.
3. Reduction of higher-order values (`\label{lem:reduction}`, `lines 614–635`) and complete
   determination by subsets of size at most `2` (`\label{thm:k2structure}`, `lines 641–647`) on the
   repaired independent-support space `indepSupportSpace (discriminantalMatroid n 2)`, together with
   its exact quadratic dimension `1 + n + n.choose 2` and explicit basis expansion.
4. Sharpness counterexamples on `unifCircuitSpace 4 2` (`topIndicatorFinFour`) showing why the
   verbatim unshifted circuit space fails `\label{lem:reduction}`,
   and the quadratic dimension bound when `n ≥ 4`.

## Main declarations

- **Triple circuit relations (`\label{lem:triple}` and Section 5.1 explicit example)**:
  - `Papers.arxiv_2604_02480.triple_circuit_identity`,
    `Papers.arxiv_2604_02480.triple_circuit_identity_three`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun_def`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun_apply`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun_mem_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun_mem_indepSupportSpace`,
    `Papers.arxiv_2604_02480.exampleThreeTwoSetFun_univ`.
- **Higher-order reduction and complete `k = 2` characterization**:
  - `Papers.arxiv_2604_02480.shifted_triple_identity`,
    `Papers.arxiv_2604_02480.indepSupport_unifTwo_eval_eq_of_eqOn`,
    `Papers.arxiv_2604_02480.indepSupport_unifTwo_eq_of_eqOn`,
    `Papers.arxiv_2604_02480.indepSupport_unifTwo_injective_restrict`,
    `Papers.arxiv_2604_02480.indepSupportUnifTwoRestrictEquiv`,
    `Papers.arxiv_2604_02480.indepSupportUnifTwoRestrictEquiv_apply`,
    `Papers.arxiv_2604_02480.indepSupportUnifTwoRestrictEquiv_symm_apply`,
    `Papers.arxiv_2604_02480.finrank_indepSupportSpace_unifTwo`,
    `Papers.arxiv_2604_02480.indepSupport_unifTwo_quadratic_expansion`.
- **Counterexamples for verbatim `unifCircuitSpace n 2` (`n = 4`)**:
  - `Papers.arxiv_2604_02480.topIndicatorFinFour_eqOn_card_le_two`,
    `Papers.arxiv_2604_02480.not_determined_by_card_le_two_unifCircuitSpace_four`,
    `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_four_two_gt_bound`.

## Source correspondence

In `main.tex`:

- Section 5.1 (`lines 531–577`): `triple_circuit_identity_three`, `exampleThreeTwoSetFun`,
  `exampleThreeTwoSetFun_mem_unifCircuitSpace`, `exampleThreeTwoSetFun_univ`.
- Section 5.2 (`lines 587–605`): `triple_circuit_identity`.
- Section 5.3 (`lines 614–635`): `shifted_triple_identity`,
  `indepSupport_unifTwo_eval_eq_of_eqOn`.
- Section 5.4 (`lines 641–647`): `indepSupport_unifTwo_eq_of_eqOn`,
  `indepSupport_unifTwo_injective_restrict`, `indepSupportUnifTwoRestrictEquiv`.
- Section 5.5 (`lines 650–661`): `finrank_indepSupportSpace_unifTwo`.
- Section 5.6 (`lines 671–683`): `indepSupport_unifTwo_quadratic_expansion`.

## Formalization Notes

- **Unshifted circuit constraints for `n ≥ 4, k = 2` (`lines 614–661`)**: Verbatim
  `unifCircuitSpace n 2` enforces only `alphaOp C F = 0` for
  `|C| = 3`, leaving `alphaOp C (fun T ↦ F (T ∪ R))` unconstrained for nonempty `R` disjoint from
  `C`. Consequently, on `n = 4`, `topIndicatorFinFour ∈ unifCircuitSpace 4 2` agrees identically
  with `0 ∈ unifCircuitSpace 4 2` on every subset of size at most `2` (in fact at most `3`) while
  differing at `Finset.univ`, and `dim(unifCircuitSpace 4 2) = 12 > 11 = 1 + 4 + \binom{4}{2}`.
  Restricting to `indepSupportSpace (discriminantalMatroid n 2)` restores shifted triple reduction
  (`shifted_triple_identity`), unique determination by values on subsets of cardinality `≤ 2`
  (`indepSupportUnifTwoRestrictEquiv`), and exact dimension `1 + n + \binom{n}{2}`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Explicit `n = 3, k = 2` Example and Triple Circuit Identity -/

section TripleRelations

private lemma alphaOp_triple {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (G : Finset (Fin n) → ℝ) :
    alphaOp {i, j, k} G =
      G {i, j, k} - G {i, j} - G {i, k} - G {j, k} + G {i} + G {j} + G {k} - G ∅ := by
  have hij_not : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  have hj_not : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
  have hk_not : k ∉ (∅ : Finset (Fin n)) := Finset.notMem_empty k
  have hsingle : ∀ H : Finset (Fin n) → ℝ, alphaOp {k} H = H {k} - H ∅ := by
    intro H
    rw [← Finset.insert_empty (a := k), alphaOp_insert_notMem hk_not]
    simp only [alphaOp_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      tsub_zero, pow_zero, one_mul, Finset.insert_empty]
  rw [alphaOp_insert_notMem hij_not, alphaOp_insert_notMem hj_not,
    alphaOp_insert_notMem hj_not, hsingle, hsingle, hsingle, hsingle]
  simp only [Finset.insert_empty]
  ring

/-- General triple circuit identity: for any `F ∈ unifCircuitSpace n 2` and
any three pairwise distinct elements `i, j, k : Fin n`,
`F {i, j, k} = F {i, j} + F {i, k} + F {j, k} - F {i} - F {j} - F {k} + F ∅`. -/
theorem triple_circuit_identity {n : ℕ} {F : Finset (Fin n) → ℝ}
    (hF : F ∈ unifCircuitSpace n 2) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F {i, j, k} =
      F {i, j} + F {i, k} + F {j, k} - F {i} - F {j} - F {k} + F ∅ := by
  have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hzero := (mem_unifCircuitSpace_iff n 2 F).mp hF {i, j, k} hcard
  rw [alphaOp_triple hij hik hjk] at hzero
  linarith

/-- Specialization of `triple_circuit_identity` to `n = 3, k = 2` on `Finset.univ : Finset (Fin 3)`.
-/
theorem triple_circuit_identity_three {F : Finset (Fin 3) → ℝ}
    (hF : F ∈ unifCircuitSpace 3 2) :
    F Finset.univ =
      F {0, 1} + F {0, 2} + F {1, 2} - F {0} - F {1} - F {2} + F ∅ := by
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h3]
  exact triple_circuit_identity hF (by decide) (by decide) (by decide)

/-- The explicit Section 5.1 set function on `Finset (Fin 3)` taking values `0` on `∅`, `1, 2, 3`
on singletons, `5, 6, 7` on pairs, and `12` on `{0, 1, 2}`. -/
def exampleThreeTwoSetFun (S : Finset (Fin 3)) : ℝ :=
  if S = ∅ then 0
  else if S = {0} then 1
  else if S = {1} then 2
  else if S = {2} then 3
  else if S = {0, 1} then 5
  else if S = {0, 2} then 6
  else if S = {1, 2} then 7
  else 12

lemma exampleThreeTwoSetFun_def :
    exampleThreeTwoSetFun = fun S : Finset (Fin 3) ↦
      if S = ∅ then 0
      else if S = {0} then 1
      else if S = {1} then 2
      else if S = {2} then 3
      else if S = {0, 1} then 5
      else if S = {0, 2} then 6
      else if S = {1, 2} then 7
      else 12 :=
  rfl

@[simp, grind =]
lemma exampleThreeTwoSetFun_apply (S : Finset (Fin 3)) :
    exampleThreeTwoSetFun S =
      if S = ∅ then 0
      else if S = {0} then 1
      else if S = {1} then 2
      else if S = {2} then 3
      else if S = {0, 1} then 5
      else if S = {0, 2} then 6
      else if S = {1, 2} then 7
      else 12 :=
  rfl

private lemma exampleThreeTwoSetFun_evals :
    exampleThreeTwoSetFun ∅ = 0 ∧ exampleThreeTwoSetFun {0} = 1 ∧
      exampleThreeTwoSetFun {1} = 2 ∧ exampleThreeTwoSetFun {2} = 3 ∧
      exampleThreeTwoSetFun {0, 1} = 5 ∧ exampleThreeTwoSetFun {0, 2} = 6 ∧
      exampleThreeTwoSetFun {1, 2} = 7 ∧ exampleThreeTwoSetFun {0, 1, 2} = 12 := by
  simp [exampleThreeTwoSetFun_apply, Finset.ext_iff, Fin.forall_fin_succ]

/-- `exampleThreeTwoSetFun` satisfies the unique circuit relation and lies in
`unifCircuitSpace 3 2`. -/
theorem exampleThreeTwoSetFun_mem_unifCircuitSpace :
    exampleThreeTwoSetFun ∈ unifCircuitSpace 3 2 := by
  rw [mem_unifCircuitSpace_iff]
  intro C hC
  have hCeq : C = Finset.univ := Finset.eq_univ_of_card C (by simpa [Fintype.card_fin] using hC)
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [hCeq, h3, alphaOp_triple (by decide) (by decide) (by decide)]
  rcases exampleThreeTwoSetFun_evals with ⟨h0, h1, h2, h3v, h4, h5, h6, h7⟩
  linarith

/-- `exampleThreeTwoSetFun` lies in `indepSupportSpace (discriminantalMatroid 3 2)`. -/
theorem exampleThreeTwoSetFun_mem_indepSupportSpace :
    exampleThreeTwoSetFun ∈ indepSupportSpace (discriminantalMatroid 3 2) := by
  rw [← unifCircuitSpace_eq_indepSupportSpace_of_le (n := 3) (k := 2) (by decide)]
  exact exampleThreeTwoSetFun_mem_unifCircuitSpace

/-- Evaluating `exampleThreeTwoSetFun` on `Finset.univ` recovers `12` from the triple circuit
relation. -/
theorem exampleThreeTwoSetFun_univ :
    exampleThreeTwoSetFun Finset.univ = 12 := by
  rw [triple_circuit_identity_three exampleThreeTwoSetFun_mem_unifCircuitSpace]
  rcases exampleThreeTwoSetFun_evals with ⟨h0, h1, h2, h3v, h4, h5, h6, -⟩
  linarith

end TripleRelations

/-! ### 2. Repaired Higher-Order Reduction and
`k = 2` Structure -/

section K2Structure

private lemma union_sdiff_eq_sdiff_sdiff {α : Type*} [DecidableEq α] {C S T : Finset α}
    (hCS : C ⊆ S) (hTC : T ⊆ C) : T ∪ (S \ C) = S \ (C \ T) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hxT | ⟨hxS, hxC⟩)
    · exact ⟨hCS (hTC hxT), fun ⟨_, hxT'⟩ ↦ hxT' hxT⟩
    · exact ⟨hxS, fun ⟨hxC', _⟩ ↦ hxC hxC'⟩
  · rintro ⟨hxS, hnot⟩
    by_cases hxC : x ∈ C
    · exact Or.inl (by_contra fun hxT ↦ hnot ⟨hxC, hxT⟩)
    · exact Or.inr ⟨hxS, hxC⟩

private lemma triple_sdiff_pair {α : Type*} [DecidableEq α] {a b c : α}
    (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α) \ {a, b} = {c} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), by simp [hac.symm, hbc.symm]⟩

private lemma triple_sdiff_singleton {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α) \ {a} = {b, c} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hnot⟩
    · exact absurd rfl hnot
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩

/-- Shifted triple reduction identity: for any
`F ∈ indepSupportSpace (discriminantalMatroid n 2)`, any triple of distinct elements `i, j, k ∈ S`,
and `R = S \ {i, j, k}`, writing the shifted circuit constraint
`alphaOp {i, j, k} (T ↦ F (T ∪ R)) = 0` expresses `F S` as the alternating sum of values of
`F` on seven proper subsets of `S`. -/
theorem shifted_triple_identity {n : ℕ} {F : Finset (Fin n) → ℝ}
    (hF : F ∈ indepSupportSpace (discriminantalMatroid n 2)) {S : Finset (Fin n)}
    {i j k : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    F S =
      F (S \ {k}) + F (S \ {j}) + F (S \ {i}) -
        F (S \ {i, j}) - F (S \ {i, k}) - F (S \ {j, k}) +
        F (S \ {i, j, k}) := by
  let C : Finset (Fin n) := {i, j, k}
  let R : Finset (Fin n) := S \ C
  have hCS : C ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hi
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hj
      · rw [Finset.mem_singleton.mp hx]; exact hk
  have hCR : Disjoint C R := disjoint_sdiff_self_right
  have hCcirc : (discriminantalMatroid n 2).IsCircuit (C : Set (Fin n)) := by
    rw [discriminantalMatroid_finset_isCircuit_iff]
    rw [show C = {i, j, k} from rfl, Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_pair hjk]
  have hzero :=
    (mem_indepSupportSpace_iff_shifted_circuits (discriminantalMatroid_ground n 2) F).mp hF
      C R hCcirc hCR
  rw [show C = {i, j, k} from rfl, alphaOp_triple hij hik hjk] at hzero
  have hU : {i, j, k} ∪ R = S := Finset.union_sdiff_of_subset hCS
  have hU12 : {i, j} ∪ R = S \ {k} := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ C := by
      intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, show C = {i, j, k} from rfl,
      triple_sdiff_pair hik hjk]
  have hU13 : {i, k} ∪ R = S \ {j} := by
    have hsub : ({i, k} : Finset (Fin n)) ⊆ C := by
      intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hC' : C = {i, k, j} := by
      ext x; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, hC', triple_sdiff_pair hij hjk.symm]
  have hU23 : {j, k} ∪ R = S \ {i} := by
    have hsub : ({j, k} : Finset (Fin n)) ⊆ C := by
      intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hC' : C = {j, k, i} := by
      ext x; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, hC', triple_sdiff_pair hij.symm hik.symm]
  have hU1 : {i} ∪ R = S \ {j, k} := by
    have hsub : ({i} : Finset (Fin n)) ⊆ C := Finset.singleton_subset_iff.mpr (by simp [C])
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, show C = {i, j, k} from rfl,
      triple_sdiff_singleton hij hik]
  have hU2 : {j} ∪ R = S \ {i, k} := by
    have hsub : ({j} : Finset (Fin n)) ⊆ C := Finset.singleton_subset_iff.mpr (by simp [C])
    have hC' : C = {j, i, k} := by
      ext x; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, hC', triple_sdiff_singleton hij.symm hjk]
  have hU3 : {k} ∪ R = S \ {i, j} := by
    have hsub : ({k} : Finset (Fin n)) ⊆ C := Finset.singleton_subset_iff.mpr (by simp [C])
    have hC' : C = {k, i, j} := by
      ext x; simp only [C, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [union_sdiff_eq_sdiff_sdiff hCS hsub, hC', triple_sdiff_singleton hik.symm hjk.symm]
  have hU0 : ∅ ∪ R = S \ {i, j, k} := Finset.empty_union R
  rw [hU, hU12, hU13, hU23, hU1, hU2, hU3, hU0] at hzero
  linarith

/-- Higher-order reduction lemma: if `F, G ∈ indepSupportSpace
(discriminantalMatroid n 2)` agree on all subsets of cardinality at most `2`, then they agree on
every subset `S : Finset (Fin n)`. -/
theorem indepSupport_unifTwo_eval_eq_of_eqOn {n : ℕ} {F G : Finset (Fin n) → ℝ}
    (hF : F ∈ indepSupportSpace (discriminantalMatroid n 2))
    (hG : G ∈ indepSupportSpace (discriminantalMatroid n 2))
    (heq : ∀ T : Finset (Fin n), #T ≤ 2 → F T = G T) (S : Finset (Fin n)) :
    F S = G S := by
  have hind : ∀ m : ℕ, ∀ S : Finset (Fin n), #S = m → F S = G S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hmS
      by_cases hm2 : m ≤ 2
      · exact heq S (hmS ▸ hm2)
      · have hm3 : 3 ≤ #S := by omega
        obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        have hpos1 : 0 < #(S.erase i) := by
          rw [Finset.card_erase_of_mem hiS]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos1
        have hpos2 : 0 < #((S.erase i).erase j) := by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hiS]; omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos2
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk' : k ∈ S.erase i := Finset.mem_of_mem_erase hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk').1
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk'
        have hij : i ≠ j := hji.symm
        have hik : i ≠ k := hki.symm
        have hjk : j ≠ k := hkj.symm
        have hsub_lt : ∀ {U : Finset (Fin n)}, U.Nonempty → U ⊆ S → #(S \ U) < m := by
          intro U hUne hUS
          rw [← hmS]
          exact Finset.card_lt_card
            (Finset.sdiff_ssubset hUS hUne)
        rw [shifted_triple_identity hF hiS hjS hkS hij hik hjk,
          shifted_triple_identity hG hiS hjS hkS hij hik hjk]
        have eq_k := ih #(S \ {k}) (hsub_lt ⟨k, Finset.mem_singleton_self k⟩
          (Finset.singleton_subset_iff.mpr hkS)) (S \ {k}) rfl
        have eq_j := ih #(S \ {j}) (hsub_lt ⟨j, Finset.mem_singleton_self j⟩
          (Finset.singleton_subset_iff.mpr hjS)) (S \ {j}) rfl
        have eq_i := ih #(S \ {i}) (hsub_lt ⟨i, Finset.mem_singleton_self i⟩
          (Finset.singleton_subset_iff.mpr hiS)) (S \ {i}) rfl
        have eq_ij := ih #(S \ {i, j}) (hsub_lt ⟨i, by simp⟩
          (Finset.insert_subset_iff.mpr ⟨hiS, Finset.singleton_subset_iff.mpr hjS⟩))
          (S \ {i, j}) rfl
        have eq_ik := ih #(S \ {i, k}) (hsub_lt ⟨i, by simp⟩
          (Finset.insert_subset_iff.mpr ⟨hiS, Finset.singleton_subset_iff.mpr hkS⟩))
          (S \ {i, k}) rfl
        have eq_jk := ih #(S \ {j, k}) (hsub_lt ⟨j, by simp⟩
          (Finset.insert_subset_iff.mpr ⟨hjS, Finset.singleton_subset_iff.mpr hkS⟩))
          (S \ {j, k}) rfl
        have eq_ijk := ih #(S \ {i, j, k}) (hsub_lt ⟨i, by simp⟩
          (Finset.insert_subset_iff.mpr ⟨hiS,
            Finset.insert_subset_iff.mpr ⟨hjS, Finset.singleton_subset_iff.mpr hkS⟩⟩))
          (S \ {i, j, k}) rfl
        rw [eq_k, eq_j, eq_i, eq_ij, eq_ik, eq_jk, eq_ijk]
  exact hind #S S rfl

/-- Complete `k = 2` characterization: two functions in
`indepSupportSpace (discriminantalMatroid n 2)` agreeing on all subsets of size at most `2` are
equal. -/
theorem indepSupport_unifTwo_eq_of_eqOn {n : ℕ} {F G : Finset (Fin n) → ℝ}
    (hF : F ∈ indepSupportSpace (discriminantalMatroid n 2))
    (hG : G ∈ indepSupportSpace (discriminantalMatroid n 2))
    (heq : ∀ T : Finset (Fin n), #T ≤ 2 → F T = G T) : F = G :=
  funext (indepSupport_unifTwo_eval_eq_of_eqOn hF hG heq)

/-- Restriction to subsets of size at most `2` is injective on
`indepSupportSpace (discriminantalMatroid n 2)`. -/
theorem indepSupport_unifTwo_injective_restrict (n : ℕ) :
    Function.Injective
      (fun F : indepSupportSpace (discriminantalMatroid n 2) ↦
        fun T : {T : Finset (Fin n) // #T ≤ 2} ↦ F.1 T.1) := by
  intro ⟨F, hF⟩ ⟨G, hG⟩ h
  apply Subtype.ext
  exact indepSupport_unifTwo_eq_of_eqOn hF hG fun T hT ↦ congr_fun h ⟨T, hT⟩

/-- Canonical `ℝ`-linear isomorphism identifying `indepSupportSpace (discriminantalMatroid n 2)`
with arbitrary real-valued functions on `{T : Finset (Fin n) // #T ≤ 2}`. -/
noncomputable def indepSupportUnifTwoRestrictEquiv (n : ℕ) :
    indepSupportSpace (discriminantalMatroid n 2) ≃ₗ[ℝ]
      ({T : Finset (Fin n) // #T ≤ 2} → ℝ) where
  toFun F T := F.1 T.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨zetaTransform (fun T : Finset (Fin n) ↦ if #T ≤ 2 then
        mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then c ⟨U, hU⟩ else 0) T
      else 0), by
      rw [mem_indepSupportSpace_iff_of_ground_univ (discriminantalMatroid_ground n 2)]
      intro S hS
      rw [discriminantalMatroid_finset_indep_iff, not_le] at hS
      rw [mobiusTransform_zetaTransform, ite_eq_right (by omega)]⟩
  left_inv F := by
    apply indepSupport_unifTwo_injective_restrict n
    ext ⟨S, hS⟩
    change zetaTransform (fun T : Finset (Fin n) ↦ if #T ≤ 2 then
      mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then F.1 U else 0) T
      else 0) S = F.1 S
    rw [zetaTransform_apply]
    have hcongr : ∑ T ∈ S.powerset, (if #T ≤ 2 then
          mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then F.1 U else 0) T
          else 0) =
        ∑ T ∈ S.powerset,
          mobiusTransform (fun U : Finset (Fin n) ↦
            if hU : #U ≤ 2 then F.1 U else 0) T := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTS : #T ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS
      rw [ite_eq_left hTS]
    rw [hcongr, ← zetaTransform_apply, zetaTransform_mobiusTransform]
    exact dite_eq_left hS
  right_inv c := by
    ext ⟨S, hS⟩
    change zetaTransform (fun T : Finset (Fin n) ↦ if #T ≤ 2 then
      mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then c ⟨U, hU⟩ else 0) T
      else 0) S = c ⟨S, hS⟩
    rw [zetaTransform_apply]
    have hcongr : ∑ T ∈ S.powerset, (if #T ≤ 2 then
          mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then c ⟨U, hU⟩ else 0) T
          else 0) =
        ∑ T ∈ S.powerset,
          mobiusTransform (fun U : Finset (Fin n) ↦
            if hU : #U ≤ 2 then c ⟨U, hU⟩ else 0) T := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTS : #T ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hS
      rw [ite_eq_left hTS]
    rw [hcongr, ← zetaTransform_apply, zetaTransform_mobiusTransform]
    exact dite_eq_left hS

@[simp]
lemma indepSupportUnifTwoRestrictEquiv_apply (n : ℕ)
    (F : indepSupportSpace (discriminantalMatroid n 2))
    (T : {T : Finset (Fin n) // #T ≤ 2}) :
    indepSupportUnifTwoRestrictEquiv n F T = F.1 T.1 := rfl

@[simp]
lemma indepSupportUnifTwoRestrictEquiv_symm_apply (n : ℕ)
    (c : {T : Finset (Fin n) // #T ≤ 2} → ℝ) (S : Finset (Fin n)) :
    ((indepSupportUnifTwoRestrictEquiv n).symm c : Finset (Fin n) → ℝ) S =
      zetaTransform (fun T : Finset (Fin n) ↦ if #T ≤ 2 then
        mobiusTransform (fun U : Finset (Fin n) ↦ if hU : #U ≤ 2 then c ⟨U, hU⟩ else 0) T
      else 0) S := rfl

/-- Dimension formula for `k = 2` (Section 5.5):
`Module.finrank ℝ (indepSupportSpace (discriminantalMatroid n 2)) = 1 + n + Nat.choose n 2`. -/
theorem finrank_indepSupportSpace_unifTwo (n : ℕ) :
    Module.finrank ℝ (indepSupportSpace (discriminantalMatroid n 2)) =
      1 + n + Nat.choose n 2 := by
  rw [finrank_indepSupportSpace_unif n 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right]

/-- Sparse quadratic interaction model (Section 5.6): every
`F ∈ indepSupportSpace (discriminantalMatroid n 2)` decomposes uniquely into constant, linear, and
pairwise interaction terms indexed by `mobiusTransform F`. -/
theorem indepSupport_unifTwo_quadratic_expansion {n : ℕ} {F : Finset (Fin n) → ℝ}
    (hF : F ∈ indepSupportSpace (discriminantalMatroid n 2)) (S : Finset (Fin n)) :
    F S = mobiusTransform F ∅ + ∑ i ∈ S, mobiusTransform F {i} +
      ∑ p ∈ S.powersetCard 2, mobiusTransform F p := by
  have hzeta : F S = ∑ T ∈ S.powerset, mobiusTransform F T := by
    have h := congr_fun (zetaTransform_mobiusTransform F) S
    rw [zetaTransform_apply] at h
    exact h.symm
  rw [hzeta]
  let P0 := S.powersetCard 0
  let P1 := S.powersetCard 1
  let P2 := S.powersetCard 2
  have hsub0 : P0 ⊆ S.powerset := fun _ h ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  have hsub1 : P1 ⊆ S.powerset := fun _ h ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  have hsub2 : P2 ⊆ S.powerset := fun _ h ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  have hsub : P0 ∪ (P1 ∪ P2) ⊆ S.powerset :=
    Finset.union_subset hsub0 (Finset.union_subset hsub1 hsub2)
  have hsum_eq : ∑ T ∈ S.powerset, mobiusTransform F T =
      ∑ T ∈ P0 ∪ (P1 ∪ P2), mobiusTransform F T := by
    refine (Finset.sum_subset hsub fun T hTS hTnot ↦ ?_).symm
    have hgt : 2 < #T := by
      by_contra hle
      rw [not_lt] at hle
      have hSsub : T ⊆ S := Finset.mem_powerset.mp hTS
      have hmem : T ∈ P0 ∪ (P1 ∪ P2) := by
        rcases Nat.le_succ_iff.mp hle with hle1 | h2
        · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
          · have hc : #T = 0 := by omega
            exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hSsub, hc⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hSsub, h1⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hSsub, h2⟩))
      exact hTnot hmem
    refine (mem_indepSupportSpace_iff_of_ground_univ (discriminantalMatroid_ground n 2) F).mp
      hF T ?_
    rw [discriminantalMatroid_finset_indep_iff]
    omega
  have hd12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have c1 := (Finset.mem_powersetCard.mp hT1).2
    have c2 := (Finset.mem_powersetCard.mp hT2).2
    omega
  have hd012 : Disjoint P0 (P1 ∪ P2) := by
    rw [Finset.disjoint_left]
    intro T hT0 hT12
    have c0 := (Finset.mem_powersetCard.mp hT0).2
    rcases Finset.mem_union.mp hT12 with hT1 | hT2
    · have c1 := (Finset.mem_powersetCard.mp hT1).2; omega
    · have c2 := (Finset.mem_powersetCard.mp hT2).2; omega
  rw [hsum_eq, Finset.sum_union hd012, Finset.sum_union hd12]
  have hP0 : ∑ T ∈ P0, mobiusTransform F T = mobiusTransform F ∅ := by
    rw [show P0 = {∅} from Finset.powersetCard_zero S, Finset.sum_singleton]
  have hP1 : ∑ T ∈ P1, mobiusTransform F T = ∑ i ∈ S, mobiusTransform F {i} := by
    rw [show P1 = S.map ⟨singleton, Finset.singleton_injective⟩ from Finset.powersetCard_one S,
      Finset.sum_map]
    rfl
  rw [hP0, hP1, add_assoc]

/-- On subsets of cardinality at most `2`, `topIndicatorFinFour` coincides identically with `0`. -/
theorem topIndicatorFinFour_eqOn_card_le_two :
    ∀ T : Finset (Fin 4), #T ≤ 2 →
      topIndicatorFinFour T = (0 : Finset (Fin 4) → ℝ) T := by
  intro T hT
  have hne : T ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hT
    omega
  simp [topIndicatorFinFour_apply, hne]

/-- Counterexample refuting `\label{lem:reduction}` and `\label{thm:k2structure}` on the verbatim
unshifted circuit space `unifCircuitSpace 4 2`: `topIndicatorFinFour` and `0` both lie in
`unifCircuitSpace 4 2` and agree on all subsets of cardinality at most `2`, yet differ. -/
theorem not_determined_by_card_le_two_unifCircuitSpace_four :
    ∃ F G : Finset (Fin 4) → ℝ,
      F ∈ unifCircuitSpace 4 2 ∧ G ∈ unifCircuitSpace 4 2 ∧
      (∀ T : Finset (Fin 4), #T ≤ 2 → F T = G T) ∧ F ≠ G := by
  refine ⟨topIndicatorFinFour, 0, topIndicatorFinFour_mem_unifCircuitSpace,
    (unifCircuitSpace 4 2).zero_mem, topIndicatorFinFour_eqOn_card_le_two, ?_⟩
  intro h
  have hv := congr_fun h Finset.univ
  simp [topIndicatorFinFour_apply] at hv

/-- Counterexample refuting the Section 5.5 bound `\dim(\mathcal{F}_{A(n,2)}) \le 1 + n +`
`\binom{n}{2}` on the verbatim unshifted circuit space `unifCircuitSpace 4 2` (`11 < 12`). -/
theorem finrank_unifCircuitSpace_four_two_gt_bound :
    1 + 4 + Nat.choose 4 2 < Module.finrank ℝ (unifCircuitSpace 4 2) := by
  rw [finrank_unifCircuitSpace_four_two]
  decide

end K2Structure

end Papers.arxiv_2604_02480

end
