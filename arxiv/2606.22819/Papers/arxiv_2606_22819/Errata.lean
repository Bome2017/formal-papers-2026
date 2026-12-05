module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin,
"Connectivity for slice-projections of connected polymatroids", arXiv:2606.22819,
https://arxiv.org/abs/2606.22819v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_22819.Defs

/-!
# Source Discrepancies, Counterexamples, and Repaired Statements (arXiv:2606.22819)

Formal counterexamples on `Polymatroid` and `Matroid` together with sharp repaired theorems for all
statement and proof-step discrepancies in the compiled TeX source (strictly before `\end{document}`)
of Xiaxia Guan and Xian'an Jin, *"Connectivity for slice-projections of connected polymatroids"*
(`arXiv:2606.22819`).

## Main declarations

- **Section 1, Remark (lines 185–187)**:
  - `Polymatroid.erratum_remark_delete_dual_eq_dual_contract`,
    `Polymatroid.erratum_remark_not_exists_delete_dual_ne`: disproof of the remark's claim that
    `(P.delete {e}).dual ≠ P.dual.contract {e}` can occur.
  - `Polymatroid.erratum_remark_exists_connected_contract_dual_ne_dual_delete`: contrast witness on
    any nontrivial carrier showing `(P.contract {e}).dual ≠ P.dual.delete {e}` does occur, even for
    connected `1`-polymatroids on `2` elements.
  - `Polymatroid.repaired_remark_delete_dual_and_connected`: unconditional equality
    `(P.delete {e}).dual = P.dual.contract {e}` and connectedness equivalences.
- **Section 1, lines 136 and 142 (`|E| ≥ 2` omitted for `|T_e| ≥ 2` and `|T_e| = 2`)**:
  - `Polymatroid.erratum_isOneSeparation_not_forall_sliceRange_eq_one`,
    `Polymatroid.erratum_sliceRange_not_forall_connected`: disproofs on `1`-element polymatroids.
  - `Polymatroid.erratum_matroid_sliceRange_not_forall_connected`,
    `Polymatroid.erratum_matroid_singleton_free_and_loopy_witness`: disproofs on `1`-element
    connected matroids `Matroid.freeOn {e}` and `Matroid.loopyOn {e}`.
  - `Polymatroid.repaired_isOneSeparation_singleton`, `Polymatroid.repaired_sliceRange_card_ge_two`,
    `Polymatroid.repaired_ofMatroid_sliceRange_card_eq_two`,
    `Polymatroid.repaired_ofMatroid_rank_and_sliceRange`: sharp repaired statements assuming
    `2 ≤ P.E.ncard` / `2 ≤ M.E.ncard`.
- **Section 2.2, Claim 1 (lines 339 and 343)**:
  - `Papers.arxiv_2606_22819.claim1Counterexample`,
    `Papers.arxiv_2606_22819.claim1Counterexample_connected`,
    `Papers.arxiv_2606_22819.claim1Counterexample_isKPolymatroid_two`: connected `2`-polymatroid on
    `Fin 3` witnessing the discrepancy in the left-hand side of Claim 1.
  - `Papers.arxiv_2606_22819.erratum_claim1_disproof`,
    `Papers.arxiv_2606_22819.erratum_claim1_add_disproof`: disproofs of the printed Claim 1
    equivalence (both in truncated-subtraction and subtraction-free forms).
  - `Papers.arxiv_2606_22819.repaired_claim1`, `Papers.arxiv_2606_22819.repaired_claim1_sub`:
    sharp repaired equivalences using `P.dual.rk` on the left-hand side.
- **Section 3, proof step of Theorem 3.1 (line 429)**:
  - `Papers.arxiv_2606_22819.proofStepCounterexample`,
    `Papers.arxiv_2606_22819.erratum_matroid_proof_step_counterexample`,
    `Papers.arxiv_2606_22819.erratum_matroid_proof_step_not_forall`: `2`-element matroid on `Fin 2`
    (and on any nontrivial carrier) containing a loop `e' ∈ M.E \ {e}` where all four minors
    `M ／ {e}`, `M✶ ＼ {e}`, `M ＼ {e}`, and `M✶ ／ {e}` (as well as the corresponding polymatroid
    minors) remain connected.
  - `Papers.arxiv_2606_22819.repaired_matroid_proof_step`,
    `Papers.arxiv_2606_22819.repaired_matroid_dual_equal`: sharp disconnection criterion assuming
    `3 ≤ M.E.ncard`, and unconditional validity of Theorem 3.1 for all matroids.

## Source correspondence

In `Connectivity_for_slice-projections_of_connected_polymatroids.tex`
(in `arXiv:2606.22819`):
- Section 1, Remark (lines 185–187):
  `Papers.arxiv_2606_22819.erratum_remark_delete_dual_eq_dual_contract`,
  `Papers.arxiv_2606_22819.erratum_remark_not_exists_delete_dual_ne`,
  `Papers.arxiv_2606_22819.erratum_remark_exists_connected_contract_dual_ne_dual_delete`,
  `Papers.arxiv_2606_22819.repaired_remark_delete_dual_and_connected`.
- Section 1, lines 136 and 142:
  `Papers.arxiv_2606_22819.erratum_isOneSeparation_not_forall_sliceRange_eq_one`,
  `Papers.arxiv_2606_22819.erratum_sliceRange_not_forall_connected`,
  `Papers.arxiv_2606_22819.erratum_matroid_sliceRange_not_forall_connected`,
  `Papers.arxiv_2606_22819.erratum_matroid_singleton_free_and_loopy_witness`,
  `Papers.arxiv_2606_22819.repaired_isOneSeparation_singleton`,
  `Papers.arxiv_2606_22819.repaired_sliceRange_card_ge_two`,
  `Papers.arxiv_2606_22819.repaired_ofMatroid_sliceRange_card_eq_two`,
  `Papers.arxiv_2606_22819.repaired_ofMatroid_rank_and_sliceRange`.
- Section 2.2, Claim 1 (lines 339 and 343): `Papers.arxiv_2606_22819.claim1Counterexample`,
  `Papers.arxiv_2606_22819.claim1Counterexample_connected`,
  `Papers.arxiv_2606_22819.claim1Counterexample_isKPolymatroid_two`,
  `Papers.arxiv_2606_22819.erratum_claim1_disproof`,
  `Papers.arxiv_2606_22819.erratum_claim1_add_disproof`, `Papers.arxiv_2606_22819.repaired_claim1`,
  `Papers.arxiv_2606_22819.repaired_claim1_sub`.
- Section 3, proof of Theorem 3.1 (`\label{dual-equal1}`, line 429):
  `Papers.arxiv_2606_22819.proofStepCounterexample`,
  `Papers.arxiv_2606_22819.erratum_matroid_proof_step_counterexample`,
  `Papers.arxiv_2606_22819.erratum_matroid_proof_step_not_forall`,
  `Papers.arxiv_2606_22819.repaired_matroid_proof_step`,
  `Papers.arxiv_2606_22819.repaired_matroid_dual_equal`.
-/

@[expose] public section

open Set
open scoped Matroid

namespace Papers.arxiv_2606_22819

open _root_.Polymatroid

/-! ### 1. Section 1 Remark: Deletion-Duality Commutation -/

section RemarkDiscrepancy

variable {α : Type*}

/-- Disproof of the Section 1 remark assertion that `(P.delete {e}).dual ≠ P.dual.contract {e}`
can occur: natural duality unconditionally turns single-element deletion into contraction. -/
theorem erratum_remark_delete_dual_eq_dual_contract (P : Polymatroid α) (e : α) :
    (P.delete {e}).dual = P.dual.contract {e} :=
  P.delete_dual_eq_dual_contract {e}

/-- No polymatroid `P` and element `e ∈ P.E` satisfy `(P.delete {e}).dual ≠ P.dual.contract {e}`.
-/
theorem erratum_remark_not_exists_delete_dual_ne (α : Type*) :
    ¬ ∃ (P : Polymatroid α) (e : α),
      e ∈ P.E ∧ (P.delete {e}).dual ≠ P.dual.contract {e} := by
  rintro ⟨P, e, _, hne⟩
  exact hne (P.delete_dual_eq_dual_contract {e})

/-- Contrast witness confirming that the dual-contraction discrepancy
`(P.contract {e}).dual ≠ P.dual.delete {e}` does occur on any nontrivial carrier, even for a
connected `1`-polymatroid (matroid) on `2` elements. -/
theorem erratum_remark_exists_connected_contract_dual_ne_dual_delete (α : Type*) [Nontrivial α] :
    ∃ (P : Polymatroid α) (e : α),
      P.Connected ∧ P.IsKPolymatroid 1 ∧ 2 ≤ P.E.ncard ∧ e ∈ P.E ∧
        (P.contract {e}).dual ≠ P.dual.delete {e} := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := Matroid.unifOn {a, b} 1
  have hfinM : M.Finite := ⟨(finite_singleton b).insert a⟩
  let P : Polymatroid α := ofMatroid M
  have hE : P.E = {a, b} := rfl
  have ha : a ∈ P.E := mem_insert a {b}
  have hb : b ∈ P.E := mem_insert_of_mem a (mem_singleton b)
  have hMconn : M.Connected :=
    Matroid.unifOn_connected_of_pos (le_refl 1) (by rw [encard_pair hab]; rfl)
  have hPconn : P.Connected := (ofMatroid_connected_iff M).mpr hMconn
  have hcard : 2 ≤ P.E.ncard := by rw [hE, ncard_pair hab]
  have hfinE : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  have hrkA : P.rk {a} = 1 := by
    rw [ofMatroid_rk, Matroid.unifOn_rk_eq hfinE,
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert a {b})), ncard_singleton]
    rfl
  have hrkB : P.rk {b} = 1 := by
    rw [ofMatroid_rk, Matroid.unifOn_rk_eq hfinE,
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_of_mem a rfl)), ncard_singleton]
    rfl
  have hrP : P.r = 1 := by
    rw [r_def, hE, ofMatroid_rk, Matroid.unifOn_rk_eq hfinE, inter_self, ncard_pair hab]
    decide
  have hPab : P.rk {a, b} = 1 := by rw [← hE, rk_ground, hrP]
  have hsdiffA : P.E \ {a} = {b} := by
    ext x
    rw [hE]
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, hx ▸ hab.symm⟩⟩
  have hbCon : {b} ⊆ (P.contract {a}).E := by
    rw [contract_ground, hsdiffA]
  have hConB : (P.contract {a}).rk {b} = 0 := by
    rw [contract_rk, show ({b} ∪ {a} : Set α) = {a, b} by rw [union_comm]; rfl,
      hPab, hrkA, Nat.sub_self]
  have hConDualB : (P.contract {a}).dual.rk {b} = 0 := by
    have h := (P.contract {a}).dual_rk_singleton (singleton_subset_iff.mp hbCon)
    have hle := (P.contract {a}).rk_le_r ((P.contract {a}).E \ {b})
    rw [hConB] at h
    omega
  have hDelDualB : (P.dual.delete {a}).rk {b} = 1 := by
    have hbDel : {b} ⊆ P.dual.E \ {a} := by
      rw [dual_ground, hsdiffA]
    have hsdiffB : P.E \ {b} = {a} := by
      ext x
      rw [hE]
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, hx ▸ hab⟩⟩
    rw [delete_rk_of_subset _ hbDel, dual_rk_singleton P hb, hsdiffB, hrkA, hrkB, hrP]
  refine ⟨P, a, hPconn, ofMatroid_isKPolymatroid_one M, hcard, ha, fun heq ↦ ?_⟩
  have hrk := congr_arg (fun R : Polymatroid α ↦ R.rk {b}) heq
  rw [hConDualB, hDelDualB] at hrk
  omega

/-- Repaired remark statement: `P.dual` and `P` are equally connected,
`(P.delete {e}).dual = P.dual.contract {e}` holds unconditionally, and hence `P.delete {e}` and
`P.dual.contract {e}` are equally connected for every polymatroid `P` and element `e`. -/
theorem repaired_remark_delete_dual_and_connected (P : Polymatroid α) (e : α) :
    (P.dual.Connected ↔ P.Connected) ∧
      (P.delete {e}).dual = P.dual.contract {e} ∧
      ((P.delete {e}).Connected ↔ (P.dual.contract {e}).Connected) := by
  refine ⟨P.dual_connected_iff, P.delete_dual_eq_dual_contract {e}, ?_⟩
  rw [← P.delete_dual_eq_dual_contract {e}, dual_connected_iff]

end RemarkDiscrepancy

/-! ### 2. Section 1: Omitted `|E| ≥ 2` Hypothesis for `|T_e| ≥ 2` and `|T_e| = 2` -/

section SingletonGroundDiscrepancy

variable {α : Type*}

/-- Disproof of the unguarded singleton `1`-separation claim: without `2 ≤ P.E.ncard`,
`(sliceRange P e).card = 1` does not imply `IsOneSeparation P {e}`. -/
theorem erratum_isOneSeparation_not_forall_sliceRange_eq_one (α : Type*) [Nonempty α] :
    ¬ ∀ (P : Polymatroid α) (e : α),
      e ∈ P.E → (sliceRange P e).card = 1 → IsOneSeparation P {e} := by
  intro h
  obtain ⟨P, e, _, _, he, hcard, hnot⟩ := exists_connected_singleton_sliceRange_card_eq_one α
  exact hnot (h P e he hcard)

/-- Disproof of the unguarded polymatroid slice-range lower bound: without `2 ≤ P.E.ncard`, a
connected polymatroid on a singleton ground set has `(sliceRange P e).card = 1 < 2`. -/
theorem erratum_sliceRange_not_forall_connected (α : Type*) [Nonempty α] :
    ¬ ∀ (P : Polymatroid α) (e : α),
      P.Connected → e ∈ P.E → 2 ≤ (sliceRange P e).card := by
  intro h
  obtain ⟨P, e, hconn, _, he, hcard, _⟩ := exists_connected_singleton_sliceRange_card_eq_one α
  have hge := h P e hconn he
  omega

/-- Disproof of the unguarded matroid slice-range identity: without `2 ≤ M.E.ncard`, a connected
finite matroid on a singleton ground set has `(sliceRange (ofMatroid M) e).card = 1 ≠ 2`. -/
theorem erratum_matroid_sliceRange_not_forall_connected (α : Type*) [Nonempty α] :
    ¬ ∀ (M : Matroid α) [M.Finite],
      M.Connected → ∀ e ∈ M.E, (sliceRange (ofMatroid M) e).card = 2 := by
  intro h
  obtain ⟨M, hfin, e, hconn, _, he, _, hcard⟩ :=
    exists_ofMatroid_connected_singleton_sliceRange_card_eq_one α
  have heq := h M hconn e he
  omega

/-- Explicit singleton matroid counterexamples `Matroid.freeOn {e}` and `Matroid.loopyOn {e}`:
both are finite and connected, `freeOn {e}` violates `f(E) = f(E \ {e})`, `loopyOn {e}` violates
`f({e}) = 1`, and both give `(sliceRange (ofMatroid M) e).card = 1`. -/
theorem erratum_matroid_singleton_free_and_loopy_witness (α : Type*) [Nonempty α] :
    ∃ (e : α) (M₁ M₂ : Matroid α) (_ : M₁.Finite) (_ : M₂.Finite),
      M₁ = Matroid.freeOn {e} ∧ M₂ = Matroid.loopyOn {e} ∧
        M₁.Connected ∧ e ∈ M₁.E ∧ (ofMatroid M₁).rk {e} = 1 ∧
        (ofMatroid M₁).r ≠ (ofMatroid M₁).rk (M₁.E \ {e}) ∧
        (sliceRange (ofMatroid M₁) e).card = 1 ∧
        M₂.Connected ∧ e ∈ M₂.E ∧ (ofMatroid M₂).rk {e} ≠ 1 ∧
        (ofMatroid M₂).r = (ofMatroid M₂).rk (M₂.E \ {e}) ∧
        (sliceRange (ofMatroid M₂) e).card = 1 := by
  obtain ⟨e⟩ := ‹Nonempty α›
  let M₁ : Matroid α := Matroid.freeOn {e}
  let M₂ : Matroid α := Matroid.loopyOn {e}
  have hfin₁ : M₁.Finite := ⟨finite_singleton e⟩
  have hfin₂ : M₂.Finite := ⟨finite_singleton e⟩
  have hconn₁ : M₁.Connected := Matroid.freeOn_singleton_connected e
  have hconn₂ : M₂.Connected := Matroid.loopyOn_singleton_connected e
  have he₁ : e ∈ M₁.E := mem_singleton e
  have he₂ : e ∈ M₂.E := mem_singleton e
  have hrk₁ : (ofMatroid M₁).rk {e} = 1 := by
    rw [ofMatroid_rk, (Matroid.freeOn_indep (Subset.rfl : ({e} : Set α) ⊆ {e})).rk_eq_ncard,
      ncard_singleton]
  have hr₁ : (ofMatroid M₁).r = 1 := by
    rw [ofMatroid_r, ← Matroid.rk_ground, Matroid.freeOn_ground,
      (Matroid.freeOn_indep (Subset.rfl : ({e} : Set α) ⊆ {e})).rk_eq_ncard, ncard_singleton]
  have hsdiff₁ : (ofMatroid M₁).rk (M₁.E \ {e}) = 0 := by
    rw [Matroid.freeOn_ground, sdiff_self, rk_empty]
  have ha₁ : sliceAlpha (ofMatroid M₁) e = 1 := by
    rw [sliceAlpha_def, ofMatroid_ground, hsdiff₁, hr₁]
  have hb₁ : sliceBeta (ofMatroid M₁) e = 1 := by rw [sliceBeta_def, hrk₁]
  have hcard₁ : (sliceRange (ofMatroid M₁) e).card = 1 := by rw [sliceRange_card, ha₁, hb₁]
  have hrk₂ : (ofMatroid M₂).rk {e} = 0 := by
    rw [ofMatroid_rk, Matroid.rk_def, (Matroid.loopyOn_isLoop_iff.mpr (mem_singleton e)).eRk_eq]
    rfl
  have hr₂ : (ofMatroid M₂).r = 0 := by
    rw [ofMatroid_r, ← Matroid.rk_ground, Matroid.loopyOn_ground]
    exact ofMatroid_rk M₂ {e} ▸ hrk₂
  have hsdiff₂ : (ofMatroid M₂).rk (M₂.E \ {e}) = 0 := by
    rw [Matroid.loopyOn_ground, sdiff_self, rk_empty]
  have ha₂ : sliceAlpha (ofMatroid M₂) e = 0 := by
    rw [sliceAlpha_def, ofMatroid_ground, hsdiff₂, hr₂]
  have hb₂ : sliceBeta (ofMatroid M₂) e = 0 := by rw [sliceBeta_def, hrk₂]
  have hcard₂ : (sliceRange (ofMatroid M₂) e).card = 1 := by rw [sliceRange_card, ha₂, hb₂]
  refine ⟨e, M₁, M₂, hfin₁, hfin₂, rfl, rfl, hconn₁, he₁, hrk₁, by omega, hcard₁,
    hconn₂, he₂, by omega, by omega, hcard₂⟩

/-- Sharp repaired singleton separation criterion: if `2 ≤ P.E.ncard`, `e ∈ P.E`, and
`(sliceRange P e).card = 1`, then `{e}` defines a `1`-separation of `P`. -/
theorem repaired_isOneSeparation_singleton {P : Polymatroid α} (hcard : 2 ≤ P.E.ncard)
    {e : α} (he : e ∈ P.E) (hT : (sliceRange P e).card = 1) : IsOneSeparation P {e} :=
  isOneSeparation_singleton_of_sliceRange_card_eq_one hcard he hT

/-- Sharp repaired slice-range lower bound: in a connected polymatroid `P` with `2 ≤ P.E.ncard`,
every `e ∈ P.E` satisfies `2 ≤ (sliceRange P e).card`. -/
theorem repaired_sliceRange_card_ge_two {P : Polymatroid α} (hcard : 2 ≤ P.E.ncard)
    (hP : P.Connected) {e : α} (he : e ∈ P.E) : 2 ≤ (sliceRange P e).card :=
  sliceRange_card_ge_two_of_connected hP hcard he

/-- Sharp repaired matroid slice-range cardinality: in a connected finite matroid `M` with
`2 ≤ M.E.ncard`, every `e ∈ M.E` satisfies `(sliceRange (ofMatroid M) e).card = 2`. -/
theorem repaired_ofMatroid_sliceRange_card_eq_two {M : Matroid α} [M.Finite]
    (hcard : 2 ≤ M.E.ncard) (hM : M.Connected) {e : α} (he : e ∈ M.E) :
    (sliceRange (ofMatroid M) e).card = 2 :=
  ofMatroid_sliceRange_card_eq_two_of_connected hM hcard he

/-- Full sharp repaired matroid properties under `2 ≤ M.E.ncard`: every `e ∈ M.E` in a connected
finite matroid `M` with at least two elements has `(ofMatroid M).rk {e} = 1`,
`(ofMatroid M).r = (ofMatroid M).rk (M.E \ {e})`, and `(sliceRange (ofMatroid M) e).card = 2`. -/
theorem repaired_ofMatroid_rank_and_sliceRange {M : Matroid α} [M.Finite]
    (hcard : 2 ≤ M.E.ncard) (hM : M.Connected) {e : α} (he : e ∈ M.E) :
    (ofMatroid M).rk {e} = 1 ∧ (ofMatroid M).r = (ofMatroid M).rk (M.E \ {e}) ∧
      (sliceRange (ofMatroid M) e).card = 2 := by
  have hb := ofMatroid_sliceBeta_eq_one_of_connected hM hcard he
  have ha := ofMatroid_sliceAlpha_eq_zero_of_connected hM hcard he
  have hadd := sliceAlpha_add_rk_sdiff (ofMatroid M) e
  rw [sliceBeta_def] at hb
  rw [ofMatroid_ground] at hadd
  exact ⟨hb, by omega, ofMatroid_sliceRange_card_eq_two_of_connected hM hcard he⟩

end SingletonGroundDiscrepancy

/-! ### 3. Section 2.2, Claim 1: Primal vs. Dual Rank on Left-Hand Side -/

section Claim1Discrepancy

private lemma fin3_forall (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Connected `2`-polymatroid on `Set.univ : Set (Fin 3)` with `rk {0} = 2`,
`rk {1} = rk {2} = 1`, `rk {1, 2} = 2`, and `rk {0, 1} = rk {0, 2} = rk {0, 1, 2} = 3`. -/
noncomputable def claim1Counterexample : Polymatroid (Fin 3) :=
  ofSetRank Set.univ Set.finite_univ
    (fun X ↦ min 3
      (@ite ℕ ((0 : Fin 3) ∈ X) (Classical.propDecidable _) 2 0 +
        @ite ℕ ((1 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0 +
        @ite ℕ ((2 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0))
    (by simp)
    (fun X Y hXY _ ↦ by
      have hi : ∀ (k : Fin 3) (c : ℕ),
          @ite ℕ (k ∈ X) (Classical.propDecidable _) c 0 ≤
            @ite ℕ (k ∈ Y) (Classical.propDecidable _) c 0 := fun k c ↦ by
        by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y
        · simp only [hx, hy, ↓reduceIte, le_rfl]
        · exact absurd (hXY hx) hy
        · simp only [hx, hy, ↓reduceIte, Nat.zero_le]
        · simp only [hx, hy, ↓reduceIte, le_rfl]
      have h0 := hi 0 2
      have h1 := hi 1 1
      have h2 := hi 2 1
      omega)
    (fun X Y _ _ ↦ by
      have hm : ∀ (k : Fin 3) (c : ℕ),
          @ite ℕ (k ∈ X ∩ Y) (Classical.propDecidable _) c 0 +
              @ite ℕ (k ∈ X ∪ Y) (Classical.propDecidable _) c 0 =
            @ite ℕ (k ∈ X) (Classical.propDecidable _) c 0 +
              @ite ℕ (k ∈ Y) (Classical.propDecidable _) c 0 := fun k c ↦ by
        by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y <;>
          simp [mem_inter_iff, mem_union, hx, hy]
      have hi : ∀ (k : Fin 3) (c : ℕ),
          @ite ℕ (k ∈ X ∩ Y) (Classical.propDecidable _) c 0 ≤
            @ite ℕ (k ∈ X) (Classical.propDecidable _) c 0 ∧
          @ite ℕ (k ∈ X ∩ Y) (Classical.propDecidable _) c 0 ≤
            @ite ℕ (k ∈ Y) (Classical.propDecidable _) c 0 := fun k c ↦ by
        by_cases hx : k ∈ X <;> by_cases hy : k ∈ Y <;>
          simp [mem_inter_iff, hx, hy]
      have m0 := hm 0 2
      have m1 := hm 1 1
      have m2 := hm 2 1
      have i0 := hi 0 2
      have i1 := hi 1 1
      have i2 := hi 2 1
      omega)

/-- The ground set of `claim1Counterexample` is `Set.univ : Set (Fin 3)`. -/
@[simp] lemma claim1Counterexample_ground : claim1Counterexample.E = Set.univ := rfl

/-- Explicit rank evaluation for `claim1Counterexample`. -/
lemma claim1Counterexample_rk (X : Set (Fin 3)) :
    claim1Counterexample.rk X = min 3
      (@ite ℕ ((0 : Fin 3) ∈ X) (Classical.propDecidable _) 2 0 +
        @ite ℕ ((1 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0 +
        @ite ℕ ((2 : Fin 3) ∈ X) (Classical.propDecidable _) 1 0) := by
  change min 3 _ = min 3 _
  rw [inter_univ]

/-- The polymatroid `claim1Counterexample` is connected. -/
theorem claim1Counterexample_connected : claim1Counterexample.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X _ hXne hXtop
  change claim1Counterexample.rk Set.univ <
    claim1Counterexample.rk X + claim1Counterexample.rk (Set.univ \ X)
  rw [claim1Counterexample_rk, claim1Counterexample_rk, claim1Counterexample_rk]
  by_cases h0 : (0 : Fin 3) ∈ X <;> by_cases h1 : (1 : Fin 3) ∈ X <;>
    by_cases h2 : (2 : Fin 3) ∈ X
  · exact absurd (eq_univ_iff_forall.mpr (fin3_forall (· ∈ X) h0 h1 h2)) hXtop
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · obtain ⟨x, hx⟩ := hXne
    exact absurd hx (fin3_forall (· ∉ X) h0 h1 h2 x)

/-- The polymatroid `claim1Counterexample` is a `2`-polymatroid. -/
theorem claim1Counterexample_isKPolymatroid_two : claim1Counterexample.IsKPolymatroid 2 := by
  rw [isKPolymatroid_iff]
  refine fin3_forall (fun e ↦ claim1Counterexample.rk {e} ≤ 2) ?_ ?_ ?_ <;>
    · rw [claim1Counterexample_rk]; simp

/-- The polymatroid `claim1Counterexample` is not a `1`-polymatroid (since `rk {0} = 2`). -/
theorem claim1Counterexample_not_isKPolymatroid_one : ¬ claim1Counterexample.IsKPolymatroid 1 := by
  intro h
  have h0 := h 0 (mem_univ 0)
  rw [claim1Counterexample_rk] at h0
  simp at h0

/-- Witness data at `e = 0`, `j = 1 ∈ dualSliceRange 0`, and `I = {1}` inside
`claim1Counterexample`: the primal rank test `rk {1} > rk {0, 1} - 1` (`1 > 2`) is false while
the right-hand side `rk {2} < rk {0, 2} - (rk {0} - 1)` (`1 < 2`) is true. -/
theorem claim1Counterexample_witness :
    claim1Counterexample.Connected ∧ claim1Counterexample.IsKPolymatroid 2 ∧
      (0 : Fin 3) ∈ claim1Counterexample.E ∧
      (1 : ℕ) ∈ dualSliceRange claim1Counterexample 0 ∧
      ({1} : Set (Fin 3)) ⊆ claim1Counterexample.E \ {0} ∧
      claim1Counterexample.rk {1} = 1 ∧
      claim1Counterexample.rk (insert 0 {1}) = 3 ∧
      claim1Counterexample.rk (claim1Counterexample.E \ insert 0 {1}) = 1 ∧
      claim1Counterexample.rk (claim1Counterexample.E \ {1}) = 3 ∧
      claim1Counterexample.rk {0} = 2 := by
  have hr0 : claim1Counterexample.rk {0} = 2 := by
    rw [claim1Counterexample_rk]; simp
  have hr1 : claim1Counterexample.rk {1} = 1 := by
    rw [claim1Counterexample_rk]; simp
  have hr01 : claim1Counterexample.rk (insert 0 {1}) = 3 := by
    rw [claim1Counterexample_rk]; simp
  have hr2 : claim1Counterexample.rk (claim1Counterexample.E \ insert 0 {1}) = 1 := by
    rw [claim1Counterexample_ground, claim1Counterexample_rk]; simp
  have hr02 : claim1Counterexample.rk (claim1Counterexample.E \ {1}) = 3 := by
    rw [claim1Counterexample_ground, claim1Counterexample_rk]; simp
  have hr12 : claim1Counterexample.rk (claim1Counterexample.E \ {0}) = 2 := by
    rw [claim1Counterexample_ground, claim1Counterexample_rk]; simp
  have hrE : claim1Counterexample.r = 3 := by
    rw [r_def, claim1Counterexample_ground, claim1Counterexample_rk]; simp
  have hj : (1 : ℕ) ∈ dualSliceRange claim1Counterexample 0 := by
    rw [mem_dualSliceRange_iff, dualSliceAlpha_eq_zero claim1Counterexample (mem_univ 0),
      dualSliceBeta_eq claim1Counterexample (mem_univ 0), sliceAlpha_def, sliceBeta_def,
      hr0, hr12, hrE]
    omega
  exact ⟨claim1Counterexample_connected, claim1Counterexample_isKPolymatroid_two, mem_univ 0, hj,
    by simp, hr1, hr01, hr2, hr02, hr0⟩

/-- Disproof of the printed Section 2.2 Claim 1 equivalence using `P.rk` on the left-hand side:
it fails even for connected `2`-polymatroids on `Fin 3`. -/
theorem erratum_claim1_disproof :
    ¬ (∀ (P : Polymatroid (Fin 3)), P.Connected → P.IsKPolymatroid 2 →
      ∀ e ∈ P.E, ∀ j ∈ dualSliceRange P e, ∀ I ⊆ P.E \ {e},
        (P.rk I > P.rk (insert e I) - j ↔
          P.rk (P.E \ insert e I) < P.rk (P.E \ I) - (P.rk {e} - j))) := by
  intro h
  obtain ⟨hc, hk, he, hj, hI, hr1, hr01, hr2, hr02, hr0⟩ := claim1Counterexample_witness
  have hiff := h claim1Counterexample hc hk 0 he 1 hj {1} hI
  rw [hr1, hr01, hr2, hr02, hr0] at hiff
  omega

/-- Disproof of the subtraction-free version of the printed Section 2.2 Claim 1 equivalence using
`P.rk` on the left-hand side. -/
theorem erratum_claim1_add_disproof :
    ¬ (∀ (P : Polymatroid (Fin 3)), P.Connected → P.IsKPolymatroid 2 →
      ∀ e ∈ P.E, ∀ j ∈ dualSliceRange P e, ∀ I ⊆ P.E \ {e},
        (P.rk (insert e I) < P.rk I + j ↔
          P.rk (P.E \ insert e I) + (P.rk {e} - j) < P.rk (P.E \ I))) := by
  intro h
  obtain ⟨hc, hk, he, hj, hI, hr1, hr01, hr2, hr02, hr0⟩ := claim1Counterexample_witness
  have hiff := h claim1Counterexample hc hk 0 he 1 hj {1} hI
  rw [hr1, hr01, hr2, hr02, hr0] at hiff
  omega

/-- Sharp repaired Claim 1 equivalence: for any polymatroid `P`, `e ∈ P.E`,
`j ∈ dualSliceRange P e`, and `I ⊆ P.E \ {e}`, replacing `P.rk` by `P.dual.rk` on the left-hand
side gives `P.dual.rk (insert e I) < P.dual.rk I + j ↔
P.rk (P.E \ insert e I) + (P.rk {e} - j) < P.rk (P.E \ I)`. -/
theorem repaired_claim1 {α : Type*} (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    {j : ℕ} (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    P.dual.rk (insert e I) < P.dual.rk I + j ↔
      P.rk (P.E \ insert e I) + (P.rk {e} - j) < P.rk (P.E \ I) := by
  classical
  have hIE : I ⊆ P.E := hI.trans sdiff_subset
  have hinsE : insert e I ⊆ P.E := insert_subset he hIE
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  let finI := (P.finite_ground.subset hIE).toFinset
  let finIns := (P.finite_ground.subset hinsE).toFinset
  have hfinIns : finIns = insert e finI := by
    ext x
    simp only [finIns, finI, Finite.mem_toFinset, Finset.mem_insert, mem_insert_iff]
  have he_not_finI : e ∉ finI := by simp [finI, heI]
  have hsum : ∑ i ∈ finIns, P.rk {i} = P.rk {e} + ∑ i ∈ finI, P.rk {i} := by
    rw [hfinIns, Finset.sum_insert he_not_finI]
  have h1 := P.dual_rk_add_r hIE
  have h2 := P.dual_rk_add_r hinsE
  change P.dual.rk I + P.r = P.rk (P.E \ I) + ∑ i ∈ finI, P.rk {i} at h1
  change P.dual.rk (insert e I) + P.r = P.rk (P.E \ insert e I) + ∑ i ∈ finIns, P.rk {i} at h2
  rw [hsum] at h2
  have hj_le := le_rk_singleton_of_mem_dualSliceRange P he hj
  omega

/-- Guarded natural-subtraction form of the repaired Claim 1 equivalence: since
`j ≤ P.dual.rk (insert e I)` and `P.rk {e} - j ≤ P.rk (P.E \ I)` for all `e ∈ P.E`,
`j ∈ dualSliceRange P e`, and `I ⊆ P.E \ {e}`, neither subtraction truncates. -/
theorem repaired_claim1_sub {α : Type*} (P : Polymatroid α) {e : α} (he : e ∈ P.E)
    {j : ℕ} (hj : j ∈ dualSliceRange P e) {I : Set α} (hI : I ⊆ P.E \ {e}) :
    P.dual.rk I > P.dual.rk (insert e I) - j ↔
      P.rk (P.E \ insert e I) < P.rk (P.E \ I) - (P.rk {e} - j) := by
  have heI : e ∉ I := fun h ↦ (hI h).2 rfl
  have hj_dual : j ≤ P.dual.rk (insert e I) := by
    have hb := (mem_dualSliceRange_iff.mp hj).2
    rw [dualSliceBeta_def, sliceBeta_def] at hb
    exact hb.trans (P.dual.rk_mono (singleton_subset_iff.mpr (mem_insert e I)))
  have hsub_compl : P.rk {e} - j ≤ P.rk (P.E \ I) :=
    (Nat.sub_le _ _).trans (P.rk_mono (singleton_subset_iff.mpr ⟨he, heI⟩))
  have hrep := repaired_claim1 P he hj hI
  omega

end Claim1Discrepancy

/-! ### 4. Section 3: Proof Step for Loop Elements in Two-Element Matroids -/

section MatroidProofStepDiscrepancy

private lemma fin2_forall (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Two-element matroid on `Fin 2` with unique base `{0}`, so `0` is a coloop and `1` is a
loop. -/
def proofStepCounterexample : Matroid (Fin 2) :=
  Matroid.uniqueBaseOn {0} Set.univ

private lemma twoElemUniqueBase_props {α : Type*} {a b : α} (hab : a ≠ b) :
    let M : Matroid α := Matroid.uniqueBaseOn {a} {a, b}
    M.Finite ∧ M.E = {a, b} ∧ a ∈ M.E ∧ b ∈ M.E \ {a} ∧ M.IsLoop b ∧
      (M ／ {a}).Connected ∧ (M✶ ＼ {a}).Connected ∧
      (M ＼ {a}).Connected ∧ (M✶ ／ {a}).Connected := by
  intro M
  have hfin : M.Finite := ⟨(finite_singleton b).insert a⟩
  have hE : M.E = {a, b} := Matroid.uniqueBaseOn_ground
  have ha' : a ∈ ({a, b} : Set α) := mem_insert a {b}
  have ha : a ∈ M.E := hE ▸ ha'
  have hb : b ∈ M.E \ {a} := ⟨hE ▸ mem_insert_of_mem a (mem_singleton b), hab.symm⟩
  have hloop : M.IsLoop b := by
    rw [Matroid.isLoop_iff_forall_mem_compl_isBase]
    intro B hB
    rw [Matroid.uniqueBaseOn_isBase_iff (singleton_subset_iff.mpr ha')] at hB
    rwa [hB, hE]
  have hsdiff : M.E \ {a} = {b} := by
    ext x
    rw [hE]
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, hx ▸ hab.symm⟩⟩
  have hsub : (M.E \ {a}).Subsingleton := by rw [hsdiff]; exact subsingleton_singleton
  refine ⟨hfin, hE, ha, hb, hloop, ?_, ?_, ?_, ?_⟩ <;>
    exact Matroid.connected_of_subsingleton_ground (by simpa [Matroid.dual_ground] using hsub)

/-- Concrete `Fin 2` counterexample to the Section 3 proof step: `proofStepCounterexample` has
`M.E = Set.univ`, `1 ∈ M.E \ {0}`, and `M.IsLoop 1` (`M.rk {1} = 0`), yet all four single-element
minors `M ／ {0}`, `M✶ ＼ {0}`, `M ＼ {0}`, and `M✶ ／ {0}` (together with their `ofMatroid`
polymatroids and `P / 0`, `P^* \ 0`, `P \ 0`, `P^* / 0`) are connected. -/
theorem erratum_matroid_proof_step_counterexample :
    ∃ (M : Matroid (Fin 2)) (_ : M.Finite),
      M.E = Set.univ ∧ (0 : Fin 2) ∈ M.E ∧ (1 : Fin 2) ∈ M.E \ {0} ∧
        M.IsLoop 1 ∧ M.rk {1} = 0 ∧
        (M ／ {0}).Connected ∧ (M✶ ＼ {0}).Connected ∧
        (M ＼ {0}).Connected ∧ (M✶ ／ {0}).Connected ∧
        (ofMatroid (M ／ {0})).Connected ∧ (ofMatroid (M✶ ＼ {0})).Connected ∧
        (ofMatroid (M ＼ {0})).Connected ∧ (ofMatroid (M✶ ／ {0})).Connected ∧
        ((ofMatroid M).contract {0}).Connected ∧ ((ofMatroid M).dual.delete {0}).Connected ∧
        ((ofMatroid M).delete {0}).Connected ∧ ((ofMatroid M).dual.contract {0}).Connected ∧
        (sliceRange (ofMatroid M) 1).card = 1 ∧
        (dualSliceRange (ofMatroid M) 1).card = 1 := by
  have huniv : ({(0 : Fin 2), 1} : Set (Fin 2)) = Set.univ := by
    ext x; revert x
    exact fin2_forall (fun x ↦ x ∈ ({(0 : Fin 2), 1} : Set (Fin 2)) ↔ x ∈ (Set.univ : Set (Fin 2)))
      (by simp) (by simp)
  have hprops := twoElemUniqueBase_props (by decide : (0 : Fin 2) ≠ 1)
  have hEq : proofStepCounterexample = Matroid.uniqueBaseOn {(0 : Fin 2)} {0, 1} := by
    rw [proofStepCounterexample, huniv]
  rw [← hEq] at hprops
  obtain ⟨hfin, hE, h0, h1, hloop, hc1, hd1, hd2, hc2⟩ := hprops
  have hEuniv : proofStepCounterexample.E = Set.univ := by rw [hE, huniv]
  have hrk1 : proofStepCounterexample.rk {1} = 0 := by
    rw [Matroid.rk_def, hloop.eRk_eq]; rfl
  have hsdiff0 : (Set.univ \ {0} : Set (Fin 2)) = {1} := by
    ext x; revert x
    exact fin2_forall (fun x ↦ x ∈ (Set.univ \ {0} : Set (Fin 2)) ↔ x ∈ ({1} : Set (Fin 2)))
      (by simp) (by simp)
  have hncard : (proofStepCounterexample.E \ {0}).ncard ≤ 1 := by
    rw [hEuniv, hsdiff0, ncard_singleton]
  have hpc : ((ofMatroid proofStepCounterexample).contract {0}).Connected :=
    connected_of_ncard_le_one (by simpa using hncard)
  have hpdd : ((ofMatroid proofStepCounterexample).dual.delete {0}).Connected :=
    connected_of_ncard_le_one (by simpa using hncard)
  have hpd : ((ofMatroid proofStepCounterexample).delete {0}).Connected :=
    connected_of_ncard_le_one (by simpa using hncard)
  have hpdc : ((ofMatroid proofStepCounterexample).dual.contract {0}).Connected :=
    connected_of_ncard_le_one (by simpa using hncard)
  have hbeta : sliceBeta (ofMatroid proofStepCounterexample) 1 = 0 := by
    rw [sliceBeta_def, ofMatroid_rk, hrk1]
  have ha_le := sliceAlpha_le_sliceBeta (ofMatroid proofStepCounterexample) 1
  have hsr : (sliceRange (ofMatroid proofStepCounterexample) 1).card = 1 := by
    rw [sliceRange_card, hbeta]
    omega
  have hdsr : (dualSliceRange (ofMatroid proofStepCounterexample) 1).card = 1 := by
    rw [dualSliceRange_card_eq, hsr]
  exact ⟨proofStepCounterexample, hfin, hEuniv, h0, h1, hloop, hrk1,
    hc1, hd1, hd2, hc2,
    (ofMatroid_connected_iff _).mpr hc1, (ofMatroid_connected_iff _).mpr hd1,
    (ofMatroid_connected_iff _).mpr hd2, (ofMatroid_connected_iff _).mpr hc2,
    hpc, hpdd, hpd, hpdc, hsr, hdsr⟩

/-- General disproof on any nontrivial carrier `α`: having a loop `e' ∈ M.E \ {e}` does not
guarantee that any of `M ／ {e}`, `M✶ ＼ {e}`, `M ＼ {e}`, or `M✶ ／ {e}` is disconnected. -/
theorem erratum_matroid_proof_step_not_forall (α : Type*) [Nontrivial α] :
    ¬ ∀ (M : Matroid α) [M.Finite] (e e' : α),
      e ∈ M.E → e' ∈ M.E \ {e} → M.IsLoop e' →
      ¬ (M ／ {e}).Connected ∧ ¬ (M✶ ＼ {e}).Connected ∧
        ¬ (M ＼ {e}).Connected ∧ ¬ (M✶ ／ {e}).Connected := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨_, _, ha, hb, hloop, hc1, _, _, _⟩ := twoElemUniqueBase_props hab
  exact (h (Matroid.uniqueBaseOn {a} {a, b}) a b ha hb hloop).1 hc1

/-- Sharp repaired disconnection step: if `3 ≤ M.E.ncard`, `e ∈ M.E`, and `e' ∈ M.E \ {e}` is a
loop of `M`, then `M✶.rk (M.E \ {e'}) + 1 = M✶.rank`, all four matroid minors `M ／ {e}`,
`M✶ ＼ {e}`, `M ＼ {e}`, and `M✶ ／ {e}` (together with their `ofMatroid` polymatroids) are
disconnected, and `(ofMatroid M).contract {e}`, `(ofMatroid M).dual.delete {e}`,
`(ofMatroid M).delete {e}`, and `(ofMatroid M).dual.contract {e}` are disconnected. -/
theorem repaired_matroid_proof_step {α : Type*} (M : Matroid α) [M.Finite]
    (hcard : 3 ≤ M.E.ncard) {e e' : α} (he : e ∈ M.E) (he' : e' ∈ M.E \ {e})
    (hloop : M.IsLoop e') :
    M✶.rk (M.E \ {e'}) + 1 = M✶.rank ∧
      ¬ (M ／ {e}).Connected ∧ ¬ (M✶ ＼ {e}).Connected ∧
      ¬ (M ＼ {e}).Connected ∧ ¬ (M✶ ／ {e}).Connected ∧
      ¬ (ofMatroid (M ／ {e})).Connected ∧ ¬ (ofMatroid (M✶ ＼ {e})).Connected ∧
      ¬ (ofMatroid (M ＼ {e})).Connected ∧ ¬ (ofMatroid (M✶ ／ {e})).Connected ∧
      ¬ ((ofMatroid M).contract {e}).Connected ∧ ¬ ((ofMatroid M).dual.delete {e}).Connected ∧
      ¬ ((ofMatroid M).delete {e}).Connected ∧ ¬ ((ofMatroid M).dual.contract {e}).Connected := by
  have he'E : e' ∈ M.E := he'.1
  have hrk_e' : M.rk {e'} = 0 := by rw [Matroid.rk_def, hloop.eRk_eq]; rfl
  have hdual_rk : M✶.rk (M.E \ {e'}) + 1 = M✶.rank := by
    have h1 := M.dual_rk_add_rank (sdiff_subset : M.E \ {e'} ⊆ M.E)
    have h2 := M.rank_add_dual_rank
    have h3 := ncard_sdiff_singleton_add_one he'E M.ground_finite
    have hsdiff : M.E \ (M.E \ {e'}) = {e'} := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun hx ↦ ⟨hx ▸ he'E, fun h ↦ h.2 hx⟩⟩
    rw [hsdiff, hrk_e', zero_add] at h1
    omega
  have hcard_diff : 2 ≤ (M.E \ {e}).ncard := by
    have h := ncard_sdiff_singleton_add_one he M.ground_finite
    omega
  have hdel_loop : (M ＼ {e}).IsLoop e' := Matroid.delete_isLoop_iff.mpr ⟨hloop, he'.2⟩
  have hcon_loop : (M ／ {e}).IsLoop e' :=
    Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hloop.mem_closure {e}, he'.2⟩
  have hnot_del : ¬ (M ＼ {e}).Connected := fun _ ↦ by
    have heq := hdel_loop.eq_singleton_of_connected
    rw [Matroid.delete_ground] at heq
    have hnc := congr_arg Set.ncard heq
    rw [ncard_singleton] at hnc
    omega
  have hnot_con : ¬ (M ／ {e}).Connected := fun _ ↦ by
    have heq := hcon_loop.eq_singleton_of_connected
    rw [Matroid.contract_ground] at heq
    have hnc := congr_arg Set.ncard heq
    rw [ncard_singleton] at hnc
    omega
  have hnot_d_del : ¬ (M✶ ＼ {e}).Connected := fun hc ↦ hnot_con <| by
    rwa [← Matroid.dual_contract, Matroid.dual_connected_iff] at hc
  have hnot_d_con : ¬ (M✶ ／ {e}).Connected := fun hc ↦ hnot_del <| by
    rwa [← Matroid.dual_delete, Matroid.dual_connected_iff] at hc
  let P := ofMatroid M
  have he'P : e' ∈ P.E \ {e} := by rw [ofMatroid_ground]; exact he'
  have he'PE : e' ∈ P.E := he'P.1
  have hcard_Pdiff : 2 ≤ (P.E \ {e}).ncard := by rw [ofMatroid_ground]; exact hcard_diff
  have hPrk_e' : P.rk {e'} = 0 := hrk_e'
  have hPdual_rk_e' : P.dual.rk {e'} = 0 := by
    have h1 := P.dual_rk_singleton_add_r he'PE
    have hle : P.r ≤ P.rk (P.E \ {e'}) + P.rk {e'} := by
      conv_lhs => rw [← P.rk_ground, ← union_sdiff_cancel (singleton_subset_iff.mpr he'PE)]
      exact (P.rk_union_le_add {e'} (P.E \ {e'})).trans_eq (add_comm _ _)
    have hle2 := P.rk_le_r (P.E \ {e'})
    omega
  have hPcon : ¬ (P.contract {e}).Connected := fun h ↦ by
    apply h.not_isLoop_of_two_le_ncard (by simpa using hcard_Pdiff) e'
    refine ⟨by simpa using he'P, ?_⟩
    have hle : P.rk ({e'} ∪ {e}) ≤ P.rk {e'} + P.rk {e} := P.rk_union_le_add {e'} {e}
    rw [contract_rk]
    omega
  have hPdel : ¬ (P.delete {e}).Connected := fun h ↦ by
    apply h.not_isLoop_of_two_le_ncard (by simpa using hcard_Pdiff) e'
    refine ⟨by simpa using he'P, ?_⟩
    rw [delete_rk_of_subset _ (by simpa using singleton_subset_iff.mpr he'P), hPrk_e']
  have hPd_del : ¬ (P.dual.delete {e}).Connected := fun h ↦ by
    apply h.not_isLoop_of_two_le_ncard (by simpa using hcard_Pdiff) e'
    refine ⟨by simpa using he'P, ?_⟩
    rw [delete_rk_of_subset _ (by simpa using singleton_subset_iff.mpr he'P), hPdual_rk_e']
  have hPd_con : ¬ (P.dual.contract {e}).Connected := fun h ↦ by
    apply h.not_isLoop_of_two_le_ncard (by simpa using hcard_Pdiff) e'
    refine ⟨by simpa using he'P, ?_⟩
    have hle : P.dual.rk ({e'} ∪ {e}) ≤ P.dual.rk {e'} + P.dual.rk {e} :=
      P.dual.rk_union_le_add {e'} {e}
    rw [contract_rk]
    omega
  exact ⟨hdual_rk, hnot_con, hnot_d_del, hnot_del, hnot_d_con,
    fun h ↦ hnot_con ((ofMatroid_connected_iff _).mp h),
    fun h ↦ hnot_d_del ((ofMatroid_connected_iff _).mp h),
    fun h ↦ hnot_del ((ofMatroid_connected_iff _).mp h),
    fun h ↦ hnot_d_con ((ofMatroid_connected_iff _).mp h),
    hPcon, hPd_del, hPdel, hPd_con⟩

/-- Unconditional validity of the matroid minor connectedness duality result: for every matroid `M`
(even without finiteness or cardinality restrictions) and every `e : α`, `M ／ {e}` and
`M✶ ＼ {e}` are equally connected, and `M ＼ {e}` and `M✶ ／ {e}` are equally connected. -/
theorem repaired_matroid_dual_equal {α : Type*} (M : Matroid α) (e : α) :
    ((M ／ {e}).Connected ↔ (M✶ ＼ {e}).Connected) ∧
      ((M ＼ {e}).Connected ↔ (M✶ ／ {e}).Connected) := by
  rw [← Matroid.dual_contract, ← Matroid.dual_delete, Matroid.dual_connected_iff,
    Matroid.dual_connected_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

end MatroidProofStepDiscrepancy

end Papers.arxiv_2606_22819
