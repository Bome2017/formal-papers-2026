module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2607_26334/README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2607_26334.MajorityVoting

/-!
# Closed-Form Enumeration of Majority Voting and Multi-Lane Arrival End States

This module formalizes Section 4 and the main Theorem 1 of Aurora Hiveley and Doron Zeilberger,
*"The Combinatorics of Multi-Lane
Merging"*, `arXiv:2607.26334v1`.

For any weakly decreasing end state `x = (x_1, ..., x_k)` with `∑ i, x_i = n`, let `(p_1, ..., p_r)`
be the integer partition of `k` recording the value multiplicities of `(x_1, ..., x_k)` in frequency
notation (`freqPartition x`). Both `k`-candidate majority voting sequences
and `k`-lane arrival sequences resolving to `x` are counted by the closed
formula
`F(x_1, ..., x_k) = Nat.multinomial Finset.univ x * (freqPartition x).parts.multinomial`.
Specializing to `k = 2` lanes recovers Theorem 6 of Bardenova, Clair, Tiefenbruck, and Zeilberger
(`main.tex:500-508`).

## Main declarations

- `Papers.arxiv_2607_26334.freqOf`, `Papers.arxiv_2607_26334.freqPartition`: frequency-notation
  integer partition `(p_1, ..., p_r)` of `k` induced by `(x_1, ..., x_k)`.
- `Papers.arxiv_2607_26334.closedForm`: the product-of-multinomials formula `F(x_1, ..., x_k)`.
- `Papers.arxiv_2607_26334.card_votingEndState_eq_closedForm`: Lemma 7,
  counting `k`-candidate majority voting sequences with popularity-sorted end state `v`.
- `Papers.arxiv_2607_26334.example4EndState`,
  `Papers.arxiv_2607_26334.parts_freqPartition_example4EndState`,
  `Papers.arxiv_2607_26334.closedForm_example4EndState`: Example 4 (`(4, 3, 3, 2)` giving
  partition `(2, 1, 1)` of `4` and `F(4, 3, 3, 2) = 3,326,400`).
- `Papers.arxiv_2607_26334.card_arrivalEndState_eq_card_votingEndState`,
  `Papers.arxiv_2607_26334.card_arrivalEndState_eq_closedForm`: Theorem 1,
  counting `k`-lane arrival sequences with end state `(x_1, ..., x_k)`.
- `Papers.arxiv_2607_26334.closedForm_two_gt`, `Papers.arxiv_2607_26334.closedForm_two_eq`,
  `Papers.arxiv_2607_26334.card_arrivalEndState_two_lanes`: 2-lane specialization matching
  Bardenova et al. (`2 * (x + y).choose x` for `y < x` and `(2 * x).choose x` for `y = x`).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- Theorem 1 preview (`main.tex:94-98`) & `\label{thm:arr_cf}` (`main.tex:490-498`):
  `Papers.arxiv_2607_26334.freqPartition`, `Papers.arxiv_2607_26334.closedForm`,
  `Papers.arxiv_2607_26334.card_arrivalEndState_eq_closedForm`.
- `\label{lem:maj_cf}` (`main.tex:465-484`):
  `Papers.arxiv_2607_26334.card_votingEndState_eq_closedForm`.
- Example (`main.tex:471-476`): `Papers.arxiv_2607_26334.example4EndState`,
  `Papers.arxiv_2607_26334.parts_freqPartition_example4EndState`,
  `Papers.arxiv_2607_26334.closedForm_example4EndState`.
- 2-lane specialization (`main.tex:500-508`): `Papers.arxiv_2607_26334.closedForm_two_gt`,
  `Papers.arxiv_2607_26334.closedForm_two_eq`,
  `Papers.arxiv_2607_26334.card_arrivalEndState_two_lanes`.

## Formalization Notes

- Standing weakly decreasing end-state convention (`main.tex:59, 340, 466, 491`): both arrival end
  states `(x_1, ..., x_k)` (`arrivalEndState_antitone`) and popularity-sorted voting end states
  `(v_1, ..., v_k)` (`votingEndState_antitone`) satisfy `x_1 ≥ ⋯ ≥ x_k` with `∑ i, x_i = n`
  (including any trailing `0` entries for empty lanes or unvoted candidates in the frequency
  partition of `k`). We state `Antitone` and `∑ i, x i = n` explicitly and also prove that the
  corresponding counts vanish whenever either condition fails.
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

open YoungDiagram TauCeti

/-! ### Frequency-Notation Partition of `k` and Closed-Form Function `F(x_1, ..., x_k)` -/

/-- Multiplicity of value `m : ℕ` among the `k` coordinates of `x : Fin k → ℕ`. -/
def freqOf {k : ℕ} (x : Fin k → ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ x i = m).card

theorem freqOf_def {k : ℕ} (x : Fin k → ℕ) (m : ℕ) :
    freqOf x m = (Finset.univ.filter fun i : Fin k ↦ x i = m).card :=
  rfl

/-- `freqOf x m` agrees with `Multiset.count m (List.ofFn x : Multiset ℕ)`. -/
theorem freqOf_eq_count_ofFn {k : ℕ} (x : Fin k → ℕ) (m : ℕ) :
    freqOf x m = Multiset.count m (List.ofFn x : Multiset ℕ) :=
  (count_coe_ofFn_eq_card_filter x m).symm

/-- The integer partition `(p_1, ..., p_r)` of `k` defined by `(x_1, ..., x_k)` in frequency
notation (`main.tex:97, 468, 493`). -/
def freqPartition {k : ℕ} (x : Fin k → ℕ) : k.Partition where
  parts := (Finset.image x Finset.univ).val.map (freqOf x)
  parts_pos {p} hp := by
    rcases Multiset.mem_map.mp hp with ⟨m, hm_val, rfl⟩
    have hm : m ∈ Finset.image x Finset.univ := hm_val
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  parts_sum := by
    change ∑ m ∈ Finset.image x Finset.univ,
      (Finset.univ.filter fun i : Fin k ↦ x i = m).card = k
    rw [← Finset.card_eq_sum_card_image x Finset.univ, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem parts_freqPartition {k : ℕ} (x : Fin k → ℕ) :
    (freqPartition x).parts = (Finset.image x Finset.univ).val.map (freqOf x) :=
  rfl

/-- **Closed-form counting function `F(x_1, ..., x_k)`** (`main.tex:96, 467, 492`):
`binom(n; x_1, ..., x_k) * binom(k; p_1, ..., p_r)`. -/
def closedForm {k : ℕ} (x : Fin k → ℕ) : ℕ :=
  Nat.multinomial Finset.univ x * (freqPartition x).parts.multinomial

theorem closedForm_def {k : ℕ} (x : Fin k → ℕ) :
    closedForm x = Nat.multinomial Finset.univ x * (freqPartition x).parts.multinomial :=
  rfl

/-- Mapping `g : β → ℕ` across `s.val` yields the same multinomial coefficient as
`Nat.multinomial s g`. -/
theorem multinomial_map_val_eq_nat_multinomial {β : Type*} (s : Finset β) (g : β → ℕ) :
    (s.val.map g).multinomial = Nat.multinomial s g := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.empty_val, Multiset.map_zero, Multiset.multinomial_zero,
      Nat.multinomial_empty]
  | cons a s' ha ih =>
    rw [Finset.cons_val, Multiset.map_cons, Multiset.multinomial_cons, ih,
      Nat.multinomial_cons ha g]
    rfl

/-- `(freqPartition x).parts.multinomial` equals `Nat.multinomial (Finset.image x Finset.univ)
(freqOf x)`. -/
theorem multinomial_parts_freqPartition {k : ℕ} (x : Fin k → ℕ) :
    (freqPartition x).parts.multinomial =
      Nat.multinomial (Finset.image x Finset.univ) (freqOf x) :=
  multinomial_map_val_eq_nat_multinomial (Finset.image x Finset.univ) (freqOf x)

/-- Two vectors `u, v : Fin k → ℕ` with the same multiset of entries have the same
`Nat.multinomial Finset.univ`. -/
theorem nat_multinomial_univ_eq_of_coe_ofFn_eq {k : ℕ} {u v : Fin k → ℕ}
    (hm : (List.ofFn u : Multiset ℕ) = (List.ofFn v : Multiset ℕ)) :
    Nat.multinomial Finset.univ u = Nat.multinomial Finset.univ v := by
  have hsum : ∑ i : Fin k, u i = ∑ i : Fin k, v i := by
    have hs := congrArg Multiset.sum hm
    simpa only [Multiset.sum_coe, List.sum_ofFn] using hs
  have hprod : ∏ i : Fin k, (u i).factorial = ∏ i : Fin k, (v i).factorial := by
    have hp := congrArg (fun M : Multiset ℕ ↦ (M.map Nat.factorial).prod) hm
    have hmap : ∀ f : Fin k → ℕ,
        (((List.ofFn f : Multiset ℕ).map Nat.factorial).prod) = ∏ i : Fin k, (f i).factorial := by
      intro f
      rw [Multiset.map_coe, Multiset.prod_coe, List.ofFn_eq_map, List.map_map]
      rfl
    simpa only [hmap] using hp
  simp only [Nat.multinomial, hsum, hprod]

/-! ### General Multinomial Fiber-Counting Theorem -/

/-- **Multinomial String-Counting Theorem**: for any finite index type `ι`, any `s : Finset α`, and
any multiplicity specification `u : α → ℕ` summing to `Fintype.card ι`, the number of functions
`f : ι → ↥s` taking each value `b ∈ s` exactly `u b` times equals `Nat.multinomial s u`. -/
theorem card_functions_into_finset_with_counts {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (u : α → ℕ) (hcard : Fintype.card ι = ∑ b ∈ s, u b) :
    (Finset.univ.filter fun f : ι → ↥s ↦
        ∀ b : ↥s, (Finset.univ.filter fun t : ι ↦ (f t).1 = b.1).card = u b.1).card =
      Nat.multinomial s u := by
  induction s using Finset.cons_induction generalizing ι with
  | empty =>
    rw [Finset.sum_empty] at hcard
    have hempty_dom : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have huniv :
        (Finset.univ.filter fun f : ι → ↥(∅ : Finset α) ↦
            ∀ b : ↥(∅ : Finset α),
              (Finset.univ.filter fun t : ι ↦ (f t).1 = b.1).card = u b.1) =
          {fun t ↦ hempty_dom.elim t} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun t ↦ hempty_dom.elim t, fun _ b ↦ (Finset.notMem_empty b.1 b.2).elim⟩
    rw [huniv, Finset.card_singleton, Nat.multinomial_empty]
  | cons a s' ha ih =>
    rw [Finset.sum_cons] at hcard
    set S := Finset.univ.filter fun f : ι → ↥(s'.cons a ha) ↦
      ∀ b : ↥(s'.cons a ha), (Finset.univ.filter fun t : ι ↦ (f t).1 = b.1).card = u b.1
    let π : (ι → ↥(s'.cons a ha)) → Finset ι :=
      fun f ↦ Finset.univ.filter fun t : ι ↦ (f t).1 = a
    have hmaps : (S : Set (ι → ↥(s'.cons a ha))).MapsTo π
        ((Finset.univ : Finset ι).powersetCard (u a)) := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hf' ⟨a, Finset.mem_cons_self a s'⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber :
        ∀ T ∈ (Finset.univ : Finset ι).powersetCard (u a),
          (S.filter fun f ↦ π f = T).card = Nat.multinomial s' u := by
      intro T hT
      have hT_card : T.card = u a := (Finset.mem_powersetCard.mp hT).2
      have hcard_compl : Fintype.card { t : ι // t ∉ T } = ∑ b ∈ s', u b := by
        have hc : Fintype.card { t : ι // t ∉ T } = (Finset.univ.filter fun t : ι ↦ t ∉ T).card :=
          Fintype.card_of_subtype (Finset.univ.filter fun t : ι ↦ t ∉ T) fun _ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsdiff : (Finset.univ.filter fun t : ι ↦ t ∉ T) = Finset.univ \ T := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rw [hc, hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          hcard, hT_card, Nat.add_sub_cancel_left]
      rw [← ih hcard_compl]
      refine Finset.card_bij
        (fun f hf (t : { t : ι // t ∉ T }) ↦
          ⟨(f t.1).1, (Finset.mem_cons.mp (f t.1).2).resolve_left fun heq ↦
            t.2 ((Finset.ext_iff.mp (Finset.mem_filter.mp hf).2 t.1).mp
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t.1, heq⟩))⟩)
        (fun f hf ↦ ?_)
        (fun f₁ hf₁ f₂ hf₂ hge ↦ ?_)
        (fun g hg ↦ ?_)
      · have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
        have hπ : π f = T := (Finset.mem_filter.mp hf).2
        have hf_cnt := (Finset.mem_filter.mp hfS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩
        have hba : b.1 ≠ a := fun heq ↦ ha (heq ▸ b.2)
        rw [← hf_cnt ⟨b.1, Finset.mem_cons_of_mem b.2⟩]
        refine Finset.card_bij (fun t _ ↦ t.1)
          (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
        have hfx : (f x).1 = b.1 := (Finset.mem_filter.mp hx).2
        have hxT : x ∉ T := fun hm ↦ by
          rw [← hπ] at hm
          exact hba (hfx.symm.trans (Finset.mem_filter.mp hm).2)
        exact ⟨⟨x, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩
      · have hπ₁ : π f₁ = T := (Finset.mem_filter.mp hf₁).2
        have hπ₂ : π f₂ = T := (Finset.mem_filter.mp hf₂).2
        funext x
        apply Subtype.ext
        by_cases hx : x ∈ T
        · have hx₁ : x ∈ π f₁ := hπ₁.symm ▸ hx
          have hx₂ : x ∈ π f₂ := hπ₂.symm ▸ hx
          have h1 : (f₁ x).1 = a := (Finset.mem_filter.mp hx₁).2
          have h2 : (f₂ x).1 = a := (Finset.mem_filter.mp hx₂).2
          exact h1.trans h2.symm
        · exact congrArg (Subtype.val : ↥s' → α) (congrFun hge ⟨x, hx⟩)
      · have hg_cnt := (Finset.mem_filter.mp hg).2
        let f0 : ι → ↥(s'.cons a ha) := fun x ↦
          if hx : x ∈ T then ⟨a, Finset.mem_cons_self a s'⟩
          else ⟨(g ⟨x, hx⟩).1, Finset.mem_cons_of_mem (g ⟨x, hx⟩).2⟩
        have hπ0 : π f0 = T := by
          ext x
          simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, f0]
          refine ⟨fun hval ↦ ?_, fun hx ↦ by rw [dite_eq_left hx]⟩
          by_contra hx
          rw [dite_eq_right hx] at hval
          exact ha (hval ▸ (g ⟨x, hx⟩).2)
        have hf0S : f0 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩
          rcases Finset.mem_cons.mp b.2 with hb_eq | hb_mem
          · have hfilt : (Finset.univ.filter fun x : ι ↦ (f0 x).1 = b.1) = T := by
              rw [hb_eq]
              exact hπ0
            rw [hfilt, hb_eq, hT_card]
          · have hba : b.1 ≠ a := fun heq ↦ ha (heq ▸ hb_mem)
            rw [← hg_cnt ⟨b.1, hb_mem⟩]
            refine Finset.card_bij
              (fun x hx ↦ ⟨x, fun hm ↦ by
                have hval := (Finset.mem_filter.mp hx).2
                simp only [f0, dite_eq_left hm] at hval
                exact hba hval.symm⟩)
              (fun x hx ↦ ?_)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun t ht ↦ ?_)
            · have hval := (Finset.mem_filter.mp hx).2
              have hnot : x ∉ T := fun hm ↦ by
                simp only [f0, dite_eq_left hm] at hval
                exact hba hval.symm
              simp only [f0, dite_eq_right hnot] at hval
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
            · refine ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
              simp only [f0, dite_eq_right t.2]
              exact (Finset.mem_filter.mp ht).2
        refine ⟨f0, Finset.mem_filter.mpr ⟨hf0S, hπ0⟩, ?_⟩
        funext t
        apply Subtype.ext
        simp only [f0, dite_eq_right t.2]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, hcard, smul_eq_mul, Nat.multinomial_cons ha u]

/-! ### Closed Form for Majority Voting Sequences -/

/-- Exact multinomial count of voting sequences `V : Fin n → Fin k` achieving a fixed per-candidate
tally vector `u : Fin k → ℕ` with `∑ d, u d = n`. -/
theorem card_voteCounts_eq_multinomial {n k : ℕ} (u : Fin k → ℕ)
    (hsum : ∑ d : Fin k, u d = n) :
    (Finset.univ.filter fun V : Fin n → Fin k ↦ voteCounts V = u).card =
      Nat.multinomial Finset.univ u := by
  have hcard_dom : Fintype.card (Fin n) = ∑ d ∈ (Finset.univ : Finset (Fin k)), u d := by
    rw [Fintype.card_fin, hsum]
  rw [← card_functions_into_finset_with_counts (Finset.univ : Finset (Fin k)) u hcard_dom]
  refine Finset.card_bij
    (fun V _ t ↦ ⟨V t, Finset.mem_univ _⟩)
    (fun V hV ↦ ?_)
    (fun V₁ _ V₂ _ h ↦ funext fun t ↦ congrArg Subtype.val (congrFun h t))
    (fun f hf ↦ ?_)
  · have hu : voteCounts V = u := (Finset.mem_filter.mp hV).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩
    rw [← hu, voteCounts_eq_card_filter]
  · have hcnt := (Finset.mem_filter.mp hf).2
    refine ⟨fun t ↦ (f t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      funext fun _ ↦ Subtype.ext rfl⟩
    ext d
    rw [voteCounts_eq_card_filter]
    exact hcnt ⟨d, Finset.mem_univ d⟩

/-- Exact multinomial count of bounded tally vectors `u : Fin k → ℕ` whose weakly decreasing sort
equals `v` (where `Antitone v` and `∑ i, v i = n`). -/
theorem card_tallyProfiles_eq_freq_multinomial {n k : ℕ} (v : Fin k → ℕ)
    (hv : Antitone v) (hsum : ∑ i : Fin k, v i = n) :
    ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
        fun u : Fin k → ℕ ↦ sortCountsDesc u = v).card =
      (freqPartition v).parts.multinomial := by
  rw [multinomial_parts_freqPartition]
  have hcard_k : Fintype.card (Fin k) = ∑ m ∈ Finset.image v Finset.univ, freqOf v m := by
    rw [Fintype.card_fin]
    exact (freqPartition v).parts_sum.symm
  rw [← card_functions_into_finset_with_counts (Finset.image v Finset.univ) (freqOf v) hcard_k]
  refine Finset.card_bij
    (fun u hu d ↦
      have hsort : sortCountsDesc u = v := (Finset.mem_filter.mp hu).2
      have hm : (List.ofFn u : Multiset ℕ) = (List.ofFn v : Multiset ℕ) :=
        (sortCountsDesc_eq_iff hv).mp hsort
      have hmem_v : u d ∈ (List.ofFn v : Multiset ℕ) := by
        rw [← hm, Multiset.mem_coe]
        exact List.mem_ofFn.mpr ⟨d, rfl⟩
      have hmem_img : u d ∈ Finset.image v Finset.univ := by
        rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem_v) with ⟨i, hi⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      ⟨u d, hmem_img⟩)
    (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ funext fun d ↦ congrArg Subtype.val (congrFun h d))
    (fun f hf ↦ ?_)
  · have hsort : sortCountsDesc u = v := (Finset.mem_filter.mp hu).2
    have hm : (List.ofFn u : Multiset ℕ) = (List.ofFn v : Multiset ℕ) :=
      (sortCountsDesc_eq_iff hv).mp hsort
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩
    rw [← count_coe_ofFn_eq_card_filter u b.1, hm, count_coe_ofFn_eq_card_filter v b.1, freqOf_def]
  · have hcnt := (Finset.mem_filter.mp hf).2
    let u0 : Fin k → ℕ := fun d ↦ (f d).1
    have hm : (List.ofFn u0 : Multiset ℕ) = (List.ofFn v : Multiset ℕ) := by
      ext m
      rw [count_coe_ofFn_eq_card_filter, count_coe_ofFn_eq_card_filter]
      by_cases hm_img : m ∈ Finset.image v Finset.univ
      · exact hcnt ⟨m, hm_img⟩
      · have h0_u : (Finset.univ.filter fun d : Fin k ↦ u0 d = m).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro d hd
          have heq : (f d).1 = m := (Finset.mem_filter.mp hd).2
          exact hm_img (heq ▸ (f d).2)
        have h0_v : (Finset.univ.filter fun i : Fin k ↦ v i = m).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have heq : v i = m := (Finset.mem_filter.mp hi).2
          exact hm_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
        rw [h0_u, h0_v]
    have hsort : sortCountsDesc u0 = v := (sortCountsDesc_eq_iff hv).mpr hm
    have hpi : u0 ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1) := by
      rw [Fintype.mem_piFinset]
      intro d
      rcases Finset.mem_image.mp (f d).2 with ⟨i, _, hi⟩
      have hvi_le : v i ≤ n := by
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hud_le : u0 d ≤ n := by
        change (f d).1 ≤ n
        rw [← hi]
        exact hvi_le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hud_le)
    exact ⟨u0, Finset.mem_filter.mpr ⟨hpi, hsort⟩, funext fun _ ↦ Subtype.ext rfl⟩

/-- **Lemma 7 (`\label{lem:maj_cf}`, `main.tex:465-469`)**: for any weakly decreasing voting end
state `v : Fin k → ℕ` summing to `n`, the number of `k`-candidate majority voting sequences of
length `n` with popularity-sorted end state `v` equals `closedForm v`. -/
theorem card_votingEndState_eq_closedForm {n k : ℕ} (v : Fin k → ℕ)
    (hv : Antitone v) (hsum : ∑ i : Fin k, v i = n) :
    (Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = v).card = closedForm v := by
  set S := Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = v
  set U := (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
    fun u : Fin k → ℕ ↦ sortCountsDesc u = v
  have hmaps : (S : Set (Fin n → Fin k)).MapsTo voteCounts U := by
    intro V hV
    have hsort : sortCountsDesc (voteCounts V) = v := (Finset.mem_filter.mp hV).2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun d ↦ ?_, hsort⟩
    rw [Finset.mem_range, voteCounts_eq_card_filter]
    exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber :
      ∀ u ∈ U, (S.filter fun V ↦ voteCounts V = u).card = Nat.multinomial Finset.univ v := by
    intro u hu
    have hsort : sortCountsDesc u = v := (Finset.mem_filter.mp hu).2
    have hm : (List.ofFn u : Multiset ℕ) = (List.ofFn v : Multiset ℕ) :=
      (sortCountsDesc_eq_iff hv).mp hsort
    have hsum_u : ∑ d : Fin k, u d = n := by
      have hs := congrArg Multiset.sum hm
      simpa only [Multiset.sum_coe, List.sum_ofFn, hsum] using hs
    have hfilt_eq :
        (S.filter fun V ↦ voteCounts V = u) =
          Finset.univ.filter fun V : Fin n → Fin k ↦ voteCounts V = u := by
      ext V
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun hVu ↦ ⟨by rw [votingEndState_def, hVu, hsort], hVu⟩⟩
    rw [hfilt_eq, card_voteCounts_eq_multinomial u hsum_u,
      nat_multinomial_univ_eq_of_coe_ofFn_eq hm]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    card_tallyProfiles_eq_freq_multinomial v hv hsum, closedForm_def, mul_comm]

/-- If `v` is not weakly decreasing, no voting sequence has popularity-sorted end state `v`. -/
theorem card_votingEndState_eq_zero_of_not_antitone {n k : ℕ} (v : Fin k → ℕ)
    (hnot : ¬ Antitone v) :
    (Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro V hV
  exact hnot ((Finset.mem_filter.mp hV).2 ▸ votingEndState_antitone V)

/-- If `∑ i, v i ≠ n`, no length-`n` voting sequence has popularity-sorted end state `v`. -/
theorem card_votingEndState_eq_zero_of_sum_ne {n k : ℕ} (v : Fin k → ℕ)
    (hne : ∑ i : Fin k, v i ≠ n) :
    (Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro V hV
  have heq : votingEndState V = v := (Finset.mem_filter.mp hV).2
  have hsumV : ∑ i : Fin k, votingEndState V i = n := by
    rw [votingEndState_def, sum_sortCountsDesc, voteCounts_def, sum_voteCountsAt_uncond,
      Fin.val_last]
  exact hne (heq ▸ hsumV)

/-! ### Example 4 (`main.tex:471-476`): End State `(4, 3, 3, 2)` -/

/-- The 4-candidate end state `(4, 3, 3, 2)` (`n = 12`, `k = 4`) from Example 4
(`main.tex:471-476`). -/
def example4EndState : Fin 4 → ℕ :=
  ![4, 3, 3, 2]

/-- In Example 4 (`(4, 3, 3, 2)` = `4^1 3^2 2^1`), the frequency partition of `k = 4` has parts
`{2, 1, 1}` (`main.tex:473`). -/
theorem parts_freqPartition_example4EndState :
    (freqPartition example4EndState).parts = ({2, 1, 1} : Multiset ℕ) := by
  decide

/-- Concrete verification of Example 4 (`main.tex:475`):
`F(4, 3, 3, 2) = binom(12; 4, 3, 3, 2) * binom(4; 2, 1, 1) = 277,200 * 12 = 3,326,400`. -/
theorem closedForm_example4EndState :
    closedForm example4EndState =
        Nat.multinomial Finset.univ example4EndState * ({2, 1, 1} : Multiset ℕ).multinomial ∧
      closedForm example4EndState = 3326400 := by
  have h1 :
      closedForm example4EndState =
        Nat.multinomial Finset.univ example4EndState * ({2, 1, 1} : Multiset ℕ).multinomial := by
    rw [closedForm_def, parts_freqPartition_example4EndState]
  refine ⟨h1, ?_⟩
  rw [h1]
  have huniv : (Finset.univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 {3})) := by decide
  have hm1 : Nat.multinomial Finset.univ example4EndState = 277200 := by
    rw [huniv, Nat.multinomial_insert (by decide), Nat.multinomial_insert (by decide),
      Nat.multinomial_insert (by decide), Nat.multinomial_singleton]
    have hsum23 : ∑ i ∈ ({3} : Finset (Fin 4)), example4EndState i = 2 := by decide
    have hsum123 : ∑ i ∈ (insert 2 {3} : Finset (Fin 4)), example4EndState i = 5 := by decide
    have hsum0123 :
        ∑ i ∈ (insert 1 (insert 2 {3}) : Finset (Fin 4)), example4EndState i = 8 := by decide
    rw [hsum0123, hsum123, hsum23]
    decide
  have hm2 : ({2, 1, 1} : Multiset ℕ).multinomial = 12 := by
    have hms : ({2, 1, 1} : Multiset ℕ) = 2 ::ₘ 1 ::ₘ {1} := rfl
    rw [hms, Multiset.multinomial_cons, Multiset.multinomial_cons, Multiset.multinomial_singleton]
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    decide
  rw [hm1, hm2]

/-! ### Main Theorem 1 (`\label{thm:arr_cf}`, `main.tex:94-98, 490-498`) -/

/-- Shape-level equinumeracy between `k`-lane arrival sequences and `k`-candidate majority voting
sequences: summing tableau multiplicities over all `T : StandardYoungTableau (diagramOfVec x hx)`
via Lemma 6 proves equal counts for every end state `x`. -/
theorem card_arrivalEndState_eq_card_votingEndState {n k : ℕ} (x : Fin k → ℕ) :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).card =
      (Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = x).card := by
  classical
  by_cases hx : Antitone x
  · let μ := diagramOfVec x hx
    let emb : StandardYoungTableau μ ↪ Sigma StandardYoungTableau :=
      ⟨fun T ↦ ⟨μ, T⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    let target : Finset (Sigma StandardYoungTableau) :=
      (Finset.univ : Finset (StandardYoungTableau μ)).map emb
    have hsig :
        ∀ {ν μ' : YoungDiagram} (U : StandardYoungTableau ν) (hν : ν = μ'),
          (⟨μ', hν ▸ U⟩ : Sigma StandardYoungTableau) = ⟨ν, U⟩ := by
      rintro _ _ _ rfl
      rfl
    have harr_maps :
        ((Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x) :
            Set (Fin n → Fin k)).MapsTo
          (fun A ↦ (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau))
          target := by
      intro A hA
      have heq : arrivalEndState A = x := (Finset.mem_filter.mp hA).2
      have hdiag : arrivalDiagram A = μ := by
        ext c
        change c ∈ diagramCells (arrivalEndState A) ↔ c ∈ diagramCells x
        rw [heq]
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨hdiag ▸ arrivalTableau A, Finset.mem_univ _, hsig (arrivalTableau A) hdiag⟩
    have hvot_maps :
        ((Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = x) :
            Set (Fin n → Fin k)).MapsTo
          (fun V ↦ (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau))
          target := by
      intro V hV
      have heq : votingEndState V = x := (Finset.mem_filter.mp hV).2
      have hdiag : votingDiagram V = μ := by
        ext c
        change c ∈ diagramCells (votingEndState V) ↔ c ∈ diagramCells x
        rw [heq]
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨hdiag ▸ votingTableau V, Finset.mem_univ _, hsig (votingTableau V) hdiag⟩
    rw [Finset.card_eq_sum_card_fiberwise harr_maps, Finset.card_eq_sum_card_fiberwise hvot_maps,
      Finset.sum_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hfA :
        ((Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).filter
            fun A ↦ (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau) =
              emb T) =
          Finset.univ.filter fun A : Fin n → Fin k ↦ ArrivalResolvesTo A T := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
      refine ⟨And.right, fun hres ↦ ⟨?_, hres⟩⟩
      ext i
      rw [arrivalEndState_eq_of_resolvesTo hres i, rowLen_diagramOfVec_of_lt hx i.isLt]
    have hfV :
        ((Finset.univ.filter fun V : Fin n → Fin k ↦ votingEndState V = x).filter
            fun V ↦ (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau) =
              emb T) =
          Finset.univ.filter fun V : Fin n → Fin k ↦ VotingResolvesTo V T := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
      refine ⟨And.right, fun hres ↦ ⟨?_, hres⟩⟩
      ext i
      rw [votingEndState_eq_of_resolvesTo hres i, rowLen_diagramOfVec_of_lt hx i.isLt]
    rw [hfA, hfV]
    exact card_arrivalResolvesTo_eq_card_votingResolvesTo n k T
  · have hA0 : (Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      exact hx ((Finset.mem_filter.mp hA).2 ▸ arrivalEndState_antitone A)
    rw [hA0, card_votingEndState_eq_zero_of_not_antitone x hx]

/-- **Theorem 1 (`\label{thm:arr_cf}`, `main.tex:94-98, 490-498`)**: for any weakly decreasing
`k`-lane end state `x = (x_1, ..., x_k)` summing to `n`, the number of `k`-lane arrival sequences of
length `n` resolving to `x` equals
`closedForm x = Nat.multinomial Finset.univ x * (freqPartition x).parts.multinomial`. -/
theorem card_arrivalEndState_eq_closedForm {n k : ℕ} (x : Fin k → ℕ)
    (hx : Antitone x) (hsum : ∑ i : Fin k, x i = n) :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).card = closedForm x := by
  rw [card_arrivalEndState_eq_card_votingEndState, card_votingEndState_eq_closedForm x hx hsum]

/-- Equivalent statement of Theorem 1 directly in terms of `ArrivalResolvesToEndState`. -/
theorem card_arrivalResolvesToEndState_eq_closedForm {n k : ℕ} (x : Fin k → ℕ)
    (hx : Antitone x) (hsum : ∑ i : Fin k, x i = n)
    [DecidablePred fun A : Fin n → Fin k ↦ ArrivalResolvesToEndState A x] :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ ArrivalResolvesToEndState A x).card =
      closedForm x := by
  rw [← card_arrivalEndState_eq_closedForm x hx hsum]
  refine congrArg Finset.card (Finset.filter_congr fun A _ ↦ arrivalResolvesToEndState_iff A x)

/-- If `x` is not weakly decreasing, no arrival sequence resolves to `x`. -/
theorem card_arrivalEndState_eq_zero_of_not_antitone {n k : ℕ} (x : Fin k → ℕ)
    (hnot : ¬ Antitone x) :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).card = 0 := by
  rw [card_arrivalEndState_eq_card_votingEndState,
    card_votingEndState_eq_zero_of_not_antitone x hnot]

/-- If `∑ i, x i ≠ n`, no length-`n` arrival sequence resolves to `x`. -/
theorem card_arrivalEndState_eq_zero_of_sum_ne {n k : ℕ} (x : Fin k → ℕ)
    (hne : ∑ i : Fin k, x i ≠ n) :
    (Finset.univ.filter fun A : Fin n → Fin k ↦ arrivalEndState A = x).card = 0 := by
  rw [card_arrivalEndState_eq_card_votingEndState, card_votingEndState_eq_zero_of_sum_ne x hne]

/-! ### Two-Lane Specialization Matching Bardenova et al. (`main.tex:500-508`) -/

/-- When `y < x`, `closedForm ![x, y] = 2 * (x + y).choose x` (`main.tex:502-503, 508`). -/
theorem closedForm_two_gt {x y : ℕ} (hgt : y < x) :
    closedForm ![x, y] = 2 * (x + y).choose x := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hm1 : Nat.multinomial Finset.univ ![x, y] = (x + y).choose x := by
    rw [huniv, Nat.binomial_eq_choose h01]
    rfl
  have himg : Finset.image (![x, y] : Fin 2 → ℕ) Finset.univ = {x, y} := by
    rw [huniv, Finset.image_insert, Finset.image_singleton]
    rfl
  have hxy : x ≠ y := hgt.ne'
  have hfx : freqOf ![x, y] x = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℕ) i = x) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact ⟨fun hyx ↦ absurd hyx.symm hxy, fun h10 ↦ absurd h10 (by decide)⟩
    rw [freqOf_def, hfilt, Finset.card_singleton]
  have hfy : freqOf ![x, y] y = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℕ) i = y) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · exact ⟨fun hxy' ↦ absurd hxy' hxy, fun h01' ↦ absurd h01' h01⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [freqOf_def, hfilt, Finset.card_singleton]
  have hm2 : (freqPartition ![x, y]).parts.multinomial = 2 := by
    rw [multinomial_parts_freqPartition, himg, Nat.binomial_eq_choose hxy, hfx, hfy]
    decide
  rw [closedForm_def, hm1, hm2, mul_comm]

/-- When `y = x`, `closedForm ![x, x] = (2 * x).choose x` (`main.tex:504, 508`). -/
theorem closedForm_two_eq (x : ℕ) :
    closedForm ![x, x] = (2 * x).choose x := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hm1 : Nat.multinomial Finset.univ ![x, x] = (2 * x).choose x := by
    rw [huniv, Nat.binomial_eq_choose h01, two_mul]
    rfl
  have himg : Finset.image (![x, x] : Fin 2 → ℕ) Finset.univ = {x} := by
    rw [huniv, Finset.image_insert, Finset.image_singleton]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton,
      or_self]
  have hm2 : (freqPartition ![x, x]).parts.multinomial = 1 := by
    rw [multinomial_parts_freqPartition, himg, Nat.multinomial_singleton]
  rw [closedForm_def, hm1, hm2, mul_one]

/-- **Two-Lane Closed Form (`F'(x, y)`, `main.tex:500-508`)**: for `y ≤ x`, the number of 2-lane
arrival sequences of length `x + y` with `x` cars in the right lane and `y` cars in the left lane is
`2 * (x + y).choose x` if `y < x`, and `(2 * x).choose x` if `y = x`. -/
theorem card_arrivalEndState_two_lanes {x y : ℕ} (hle : y ≤ x) :
    (Finset.univ.filter fun A : TwoLaneArrivalSeq (x + y) ↦ arrivalEndState A = ![x, y]).card =
      if y < x then 2 * (x + y).choose x else (2 * x).choose x := by
  have hanti : Antitone (![x, y] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · exact hle
    · fin_cases j
      · exact absurd hij (by decide)
      · exact le_rfl
  have hsum : ∑ i : Fin 2, (![x, y] : Fin 2 → ℕ) i = x + y := by
    rw [Fin.sum_univ_two]
    rfl
  rw [card_arrivalEndState_eq_closedForm ![x, y] hanti hsum]
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [ite_eq_left hlt, closedForm_two_gt hlt]
  · rw [ite_eq_right (lt_irrefl y), closedForm_two_eq y]

end Papers.arxiv_2607_26334
