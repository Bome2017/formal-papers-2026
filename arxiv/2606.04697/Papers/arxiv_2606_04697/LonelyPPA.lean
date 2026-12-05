module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.LonelySymmetry
public import Papers.arxiv_2606_04697.MainTheorem
import Papers.arxiv_2606_04697.PigeonPPP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to `PPA` (`Lonely`) and Appendix C Stratum Counting

This module completes Section 4.4 (`arxiv_1.tex:769-846`) and Appendix C (`arxiv_1.tex:905-930`)
for `Lonely` (`PPA`):
- exact stratum cardinality (`lonely_stratum_card_mul`, `lonely_stratum_card`) via a clean
  labeling bijection;
- a public counterexample (`appendix_c_lonely_formula_counterexample`) witnessing the `2N - 1 - 2r`
  vs. `2N + 1 - 2r` typo in Appendix C (`arxiv_1.tex:913, 918-919`), while confirming the main-text
  Formula (Figure 4, `arxiv_1.tex:798`) and proving the repaired exact step identity
  (`lonely_appendix_c_step_nat`) and ratio bound (`lonely_appendix_c_step`);
- Condition (2d) (`lonely_tiling_bound`) via `tiling_optimality` and `exists_stab_perm_lonely`;
- Condition (2b) (`lonely_reducible_restrict`) reducing `Lonely_N` to `Lonely_{N^4}|_κ`;
- the headline `PPA` theorem (`lonely_no_randReducible_of_no_reducible` and
  `lonely_reducible_iff_randReducible`).
-/

public section

namespace Papers.arxiv_2606_04697

open Filter Topology

/-! ### Helper Construction for Appendix C Bijection -/

/-- Whether vertex `i` belongs to a pair of `τ` whose smaller endpoint lies in `C`. -/
private def lonelyInC {N : ℕ} (τ : (lonelyInst N).PA) (C : Finset (Fin (2 * N + 1)))
    (i : Fin (2 * N + 1)) : Prop :=
  i ∈ C ∨ ∃ a ∈ C, τ i = some (some a)

private theorem lonelyInC_mem_support {N : ℕ} {τ : (lonelyInst N).PA}
    {C : Finset (Fin (2 * N + 1))} (hC : C ⊆ lonelyLowSet τ) {i : Fin (2 * N + 1)}
    (hi : lonelyInC τ C i) : i ∈ τ.support := by
  rcases hi with hiC | ⟨a, _, hτi⟩
  · obtain ⟨j, hτi, _⟩ := mem_lonelyLowSet_iff.mp (hC hiC)
    exact PartialAssignment.mem_support_iff.mpr (by simp [hτi])
  · exact PartialAssignment.mem_support_iff.mpr (by simp [hτi])

private theorem lonelyInC_partner {N : ℕ} {τ : (lonelyInst N).PA} (hτp : IsLonelyFullPair N τ)
    {C : Finset (Fin (2 * N + 1))} {i j : Fin (2 * N + 1)}
    (hi : lonelyInC τ C i) (hτi : τ i = some (some j)) : lonelyInC τ C j := by
  rcases hi with hiC | ⟨a, haC, hτia⟩
  · exact Or.inr ⟨i, hiC, (hτp.2.2 i j).mp hτi⟩
  · have hEq : j = a := Option.some.inj (Option.some.inj (hτi.symm.trans hτia))
    exact Or.inl (hEq ▸ haC)

/-- Build a full-pair partial assignment keeping the `C`-pairs of `τ` and adding `m` disjoint
pairs given by `f : (Fin m × Bool) ↪ Free(τ)`. -/
private noncomputable def lonelyBuildPA {N m : ℕ}
    (τ : (lonelyInst N).PA) (C : Finset (Fin (2 * N + 1)))
    (f : (Fin m × Bool) ↪ { i : Fin (2 * N + 1) // i ∉ τ.support }) :
    (lonelyInst N).PA := by
  classical
  exact fun i ↦
    if lonelyInC τ C i then τ i
    else if h : ∃ p : Fin m × Bool, (f p).val = i then
      some (some (f (h.choose.1, !h.choose.2)).val)
    else none

private theorem lonelyBuildPA_of_inC {N m : ℕ} {τ : (lonelyInst N).PA}
    {C : Finset (Fin (2 * N + 1))}
    (f : (Fin m × Bool) ↪ { i : Fin (2 * N + 1) // i ∉ τ.support })
    {i : Fin (2 * N + 1)} (hi : lonelyInC τ C i) :
    lonelyBuildPA τ C f i = τ i := by
  classical
  simp only [lonelyBuildPA, hi, ↓reduceIte]

private theorem lonelyBuildPA_of_emb {N m : ℕ} {τ : (lonelyInst N).PA}
    {C : Finset (Fin (2 * N + 1))} (hC : C ⊆ lonelyLowSet τ)
    (f : (Fin m × Bool) ↪ { i : Fin (2 * N + 1) // i ∉ τ.support })
    (p : Fin m × Bool) :
    lonelyBuildPA τ C f (f p).val = some (some (f (p.1, !p.2)).val) := by
  classical
  have hnot : ¬ lonelyInC τ C (f p).val := fun h ↦ (f p).property (lonelyInC_mem_support hC h)
  have hex : ∃ q : Fin m × Bool, (f q).val = (f p).val := ⟨p, rfl⟩
  simp only [lonelyBuildPA, hnot, ↓reduceIte, hex, ↓reduceDIte]
  have hch : hex.choose = p := f.injective (Subtype.ext hex.choose_spec)
  rw [hch]

private theorem lonelyBuildPA_of_other {N m : ℕ} {τ : (lonelyInst N).PA}
    {C : Finset (Fin (2 * N + 1))}
    (f : (Fin m × Bool) ↪ { i : Fin (2 * N + 1) // i ∉ τ.support })
    {i : Fin (2 * N + 1)} (h1 : ¬ lonelyInC τ C i) (h2 : ∀ p : Fin m × Bool, (f p).val ≠ i) :
    lonelyBuildPA τ C f i = none := by
  classical
  have hnot : ¬ ∃ p : Fin m × Bool, (f p).val = i := by
    rintro ⟨p, hp⟩
    exact h2 p hp
  simp only [lonelyBuildPA, h1, ↓reduceIte, hnot, ↓reduceDIte]

private theorem lonelyBuildPA_props {N m k : ℕ} {τ : (lonelyInst N).PA}
    (hτp : IsLonelyFullPair N τ) {C : Finset (Fin (2 * N + 1))} (hC : C ⊆ lonelyLowSet τ)
    (hCm : C.card + m = k)
    (f : (Fin m × Bool) ↪ { i : Fin (2 * N + 1) // i ∉ τ.support }) :
    lonelyBuildPA τ C f ∈ lonelyP N k ∧
    PartialAssignment.ConsistentOn (lonelyHard N) (lonelyBuildPA τ C f) τ ∧
    lonelyLowSet (lonelyBuildPA τ C f) ∩ lonelyLowSet τ = C ∧
    lonelyLowSet (lonelyBuildPA τ C f) \ lonelyLowSet τ =
      Finset.univ.image (fun a : Fin m ↦ min (f (a, false)).val (f (a, true)).val) := by
  classical
  have hfull : IsLonelyFullPair N (lonelyBuildPA τ C f) := by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hi : lonelyInC τ C i
      · rw [lonelyBuildPA_of_inC f hi] at hnone; exact hτp.1 i hnone
      · by_cases hex : ∃ p : Fin m × Bool, (f p).val = i
        · obtain ⟨p, rfl⟩ := hex
          rw [lonelyBuildPA_of_emb hC f p] at hnone; cases hnone
        · have hex' : ∀ p : Fin m × Bool, (f p).val ≠ i := fun p hp ↦ hex ⟨p, hp⟩
          rw [lonelyBuildPA_of_other f hi hex'] at hnone; cases hnone
    · by_cases hi : lonelyInC τ C i
      · rw [lonelyBuildPA_of_inC f hi] at hself; exact hτp.2.1 i hself
      · by_cases hex : ∃ p : Fin m × Bool, (f p).val = i
        · obtain ⟨p, rfl⟩ := hex
          rw [lonelyBuildPA_of_emb hC f p] at hself
          have heq : (f (p.1, !p.2)).val = (f p).val := Option.some.inj (Option.some.inj hself)
          have hpeq := f.injective (Subtype.ext heq)
          have hb : (!p.2) = p.2 := congrArg Prod.snd hpeq
          cases h : p.2 <;> simp [h] at hb
        · have hex' : ∀ p : Fin m × Bool, (f p).val ≠ i := fun p hp ↦ hex ⟨p, hp⟩
          rw [lonelyBuildPA_of_other f hi hex'] at hself; cases hself
    · have hfwd : ∀ u v, lonelyBuildPA τ C f u = some (some v) →
          lonelyBuildPA τ C f v = some (some u) := fun u v huv ↦ by
        by_cases hu : lonelyInC τ C u
        · rw [lonelyBuildPA_of_inC f hu] at huv
          have hv := lonelyInC_partner hτp hu huv
          rw [lonelyBuildPA_of_inC f hv]
          exact (hτp.2.2 u v).mp huv
        · by_cases hex : ∃ p : Fin m × Bool, (f p).val = u
          · obtain ⟨p, rfl⟩ := hex
            rw [lonelyBuildPA_of_emb hC f p] at huv
            have hv : v = (f (p.1, !p.2)).val := (Option.some.inj (Option.some.inj huv)).symm
            rw [hv, lonelyBuildPA_of_emb hC f (p.1, !p.2)]
            simp
          · have hex' : ∀ p : Fin m × Bool, (f p).val ≠ u := fun p hp ↦ hex ⟨p, hp⟩
            rw [lonelyBuildPA_of_other f hu hex'] at huv; cases huv
      exact ⟨hfwd i j, hfwd j i⟩
  have hcons : PartialAssignment.ConsistentOn (lonelyHard N) (lonelyBuildPA τ C f) τ := by
    rw [lonely_consistentOn_iff hfull hτp]
    intro i a b hκi hτi
    have hiS : i ∈ τ.support := PartialAssignment.mem_support_iff.mpr (by simp [hτi])
    have hnoemb : ∀ p : Fin m × Bool, (f p).val ≠ i := fun p hp ↦ (f p).property (hp ▸ hiS)
    by_cases hiC : lonelyInC τ C i
    · rw [lonelyBuildPA_of_inC f hiC, hτi] at hκi
      exact Option.some.inj hκi.symm
    · rw [lonelyBuildPA_of_other f hiC hnoemb] at hκi; cases hκi
  have hinter : lonelyLowSet (lonelyBuildPA τ C f) ∩ lonelyLowSet τ = C := by
    ext i
    rw [Finset.mem_inter, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff]
    constructor
    · rintro ⟨⟨j₁, hκi, hlt₁⟩, ⟨j₂, hτi, _⟩⟩
      have hiS : i ∈ τ.support := PartialAssignment.mem_support_iff.mpr (by simp [hτi])
      have hnoemb : ∀ p : Fin m × Bool, (f p).val ≠ i := fun p hp ↦ (f p).property (hp ▸ hiS)
      have hiC : lonelyInC τ C i := by
        by_contra hnot
        rw [lonelyBuildPA_of_other f hnot hnoemb] at hκi; cases hκi
      rcases hiC with hiC | ⟨a, haC, hτia⟩
      · exact hiC
      · obtain ⟨j₃, hτa, hlt3⟩ := mem_lonelyLowSet_iff.mp (hC haC)
        have h1 : τ a = some (some i) := (hτp.2.2 i a).mp hτia
        have hj3 : j₃ = i := Option.some.inj (Option.some.inj (hτa.symm.trans h1))
        have hEq : a = j₂ := Option.some.inj (Option.some.inj (hτia.symm.trans hτi))
        have hEq' : j₁ = j₂ := Option.some.inj (Option.some.inj
          ((lonelyBuildPA_of_inC f (Or.inr ⟨a, haC, hτia⟩) ▸ hκi).symm.trans hτi))
        subst hj3; subst hEq; subst hEq'
        omega
    · intro hiC
      obtain ⟨j, hτi, hlt⟩ := mem_lonelyLowSet_iff.mp (hC hiC)
      exact ⟨⟨j, by rw [lonelyBuildPA_of_inC f (Or.inl hiC)]; exact hτi, hlt⟩, ⟨j, hτi, hlt⟩⟩
  have hsdiff :
      lonelyLowSet (lonelyBuildPA τ C f) \ lonelyLowSet τ =
        Finset.univ.image (fun a : Fin m ↦ min (f (a, false)).val (f (a, true)).val) := by
    ext i
    rw [Finset.mem_sdiff, mem_lonelyLowSet_iff, mem_lonelyLowSet_iff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hκi, hlt⟩, hnotτ⟩
      by_cases hiC : lonelyInC τ C i
      · rw [lonelyBuildPA_of_inC f hiC] at hκi
        exact False.elim (hnotτ ⟨j, hκi, hlt⟩)
      · by_cases hex : ∃ p : Fin m × Bool, (f p).val = i
        · obtain ⟨⟨a, b⟩, rfl⟩ := hex
          rw [lonelyBuildPA_of_emb hC f (a, b)] at hκi
          have hj : j = (f (a, !b)).val := (Option.some.inj (Option.some.inj hκi)).symm
          rw [hj] at hlt
          refine ⟨a, ?_⟩
          cases b
          · exact min_eq_left (le_of_lt hlt)
          · exact min_eq_right (le_of_lt hlt)
        · have hex' : ∀ p : Fin m × Bool, (f p).val ≠ i := fun p hp ↦ hex ⟨p, hp⟩
          rw [lonelyBuildPA_of_other f hiC hex'] at hκi; cases hκi
    · rintro ⟨a, rfl⟩
      have hne : (f (a, false)).val ≠ (f (a, true)).val := fun h ↦ by
        have := congrArg Prod.snd (f.injective (Subtype.ext h)); cases this
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left (le_of_lt hlt)]
        refine ⟨⟨(f (a, true)).val, lonelyBuildPA_of_emb hC f (a, false), hlt⟩, ?_⟩
        rintro ⟨j, hτf, _⟩
        exact (f (a, false)).property (PartialAssignment.mem_support_iff.mpr (by simp [hτf]))
      · rw [min_eq_right (le_of_lt hlt)]
        refine ⟨⟨(f (a, false)).val, lonelyBuildPA_of_emb hC f (a, true), hlt⟩, ?_⟩
        rintro ⟨j, hτf, _⟩
        exact (f (a, true)).property (PartialAssignment.mem_support_iff.mpr (by simp [hτf]))
  have hsdiff_card : (lonelyLowSet (lonelyBuildPA τ C f) \ lonelyLowSet τ).card = m := by
    rw [hsdiff]
    refine (Finset.card_image_of_injOn fun a₁ _ a₂ _ heq ↦ ?_).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
    have hmem : ∀ a : Fin m,
        min (f (a, false)).val (f (a, true)).val = (f (a, false)).val ∨
        min (f (a, false)).val (f (a, true)).val = (f (a, true)).val := fun a ↦ min_choice _ _
    rcases hmem a₁ with h1 | h1 <;> rcases hmem a₂ with h2 | h2
    · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
    · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
    · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
    · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
  have hlow_card : (lonelyLowSet (lonelyBuildPA τ C f)).card = k := by
    have hsplit :=
      Finset.card_sdiff_add_card_inter (lonelyLowSet (lonelyBuildPA τ C f)) (lonelyLowSet τ)
    rw [hsdiff_card, hinter] at hsplit
    omega
  have hsz : (lonelyBuildPA τ C f).size = 2 * k := by
    rw [← card_lonelyLowSet hfull, hlow_card]
  exact ⟨mem_lonelyP_iff.mpr ⟨hfull, hsz⟩, hcons, hinter, hsdiff⟩

/-! ### Appendix C: Exact Stratum Counting for `Lonely` -/

/-- Exact Appendix C stratum count for `Lonely` (repaired from `2N - 1 - 2r` to `2N + 1 - 2r`,
matching Figure 4 `arxiv_1.tex:798`), multiplied by `m! * 2^m` to stay in `ℕ`: for
`τ ∈ lonelyP N r` and `m = k - (r - l)`,
`|S_l| * (m! * 2^m) = C(r, l) * (2N + 1 - 2r).descFactorial (2m)`. -/
theorem lonely_stratum_card_mul {N r k l : ℕ} (hlr : l ≤ r) (hlk : r - l ≤ k)
    {τ : (lonelyInst N).PA} (hτ : τ ∈ lonelyP N r) :
    (cfilter (lonelyP N k) fun κ ↦
      PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
      (κ.support ∩ τ.support).card = 2 * (r - l)).card *
      ((k - (r - l)).factorial * 2 ^ (k - (r - l))) =
    r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * (k - (r - l))) := by
  classical
  have hτp : IsLonelyFullPair N τ := (mem_lonelyP_iff.mp hτ).1
  have hτs : τ.size = 2 * r := (mem_lonelyP_iff.mp hτ).2
  have hτL : (lonelyLowSet τ).card = r := by
    have := card_lonelyLowSet hτp; rw [hτs] at this; omega
  let m := k - (r - l)
  let Stratum := { κ : (lonelyInst N).PA //
    κ ∈ lonelyP N k ∧ PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
      (κ.support ∩ τ.support).card = 2 * (r - l) }
  let Labeled := Σ κ : Stratum,
    (Fin m ≃ { x : Fin (2 * N + 1) // x ∈ lonelyLowSet κ.val \ lonelyLowSet τ }) × (Fin m → Bool)
  let TSet := { C : Finset (Fin (2 * N + 1)) // C ⊆ lonelyLowSet τ ∧ C.card = r - l }
  let Free := { i : Fin (2 * N + 1) // i ∉ τ.support }
  let RHS := TSet × ((Fin m × Bool) ↪ Free)
  have hcard_free : Fintype.card Free = 2 * N + 1 - 2 * r := by
    have hEq : (Finset.univ \ τ.support).card = 2 * N + 1 - 2 * r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        ← PartialAssignment.size_eq_card_support, hτs]
    rw [← hEq, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
  have hcard_L : Fintype.card Labeled = Fintype.card Stratum * (m.factorial * 2 ^ m) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ κ : Stratum,
        Fintype.card ((Fin m ≃ { x : Fin (2 * N + 1) // x ∈ lonelyLowSet κ.val \ lonelyLowSet τ })
          × (Fin m → Bool)) = m.factorial * 2 ^ m := fun κ ↦ by
      have hκp := (mem_lonelyP_iff.mp κ.property.1).1
      have hκL : (lonelyLowSet κ.val).card = k := by
        have := card_lonelyLowSet hκp; rw [(mem_lonelyP_iff.mp κ.property.1).2] at this; omega
      have hIc : (lonelyLowSet κ.val ∩ lonelyLowSet τ).card = r - l := by
        have := lonely_inter_low_card hκp hτp κ.property.2.1
        rw [κ.property.2.2] at this; omega
      have hSc : (lonelyLowSet κ.val \ lonelyLowSet τ).card = m := by
        rw [Finset.card_sdiff, Finset.inter_comm, hIc, hκL]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      congr 1
      let e : Fin m ≃ { x : Fin (2 * N + 1) // x ∈ lonelyLowSet κ.val \ lonelyLowSet τ } :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hSc])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e.symm),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hcard_R :
      Fintype.card RHS = r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * m) := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, hcard_free, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm m 2]
    congr 1
    have hEq : Fintype.card TSet = ((lonelyLowSet τ).powersetCard (r - l)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun C ↦ by simp [Finset.mem_powersetCard])
    rw [hEq, Finset.card_powersetCard, hτL, Nat.choose_symm hlr]
  let partner (ρ : (lonelyInst N).PA) (i : Fin (2 * N + 1)) : Fin (2 * N + 1) :=
    ((ρ i).getD none).getD i
  let toRHS : Labeled → RHS := fun ⟨κ, e, orient⟩ ↦
    have hκp := (mem_lonelyP_iff.mp κ.property.1).1
    have hagree := (lonely_consistentOn_iff hκp hτp).mp κ.property.2.1
    have hIc : (lonelyLowSet κ.val ∩ lonelyLowSet τ).card = r - l := by
      have := lonely_inter_low_card hκp hτp κ.property.2.1
      rw [κ.property.2.2] at this; omega
    let C : TSet := ⟨lonelyLowSet κ.val ∩ lonelyLowSet τ, Finset.inter_subset_right, hIc⟩
    let endpt (p : Fin m × Bool) : Fin (2 * N + 1) :=
      if p.2 = orient p.1 then (e p.1).val else partner κ.val (e p.1).val
    have hendpt_free : ∀ p : Fin m × Bool, endpt p ∉ τ.support := fun p hsupp ↦ by
      obtain ⟨j, hκu, hlt⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e p.1).property).1
      have hnotτ : (e p.1).val ∉ lonelyLowSet τ := (Finset.mem_sdiff.mp (e p.1).property).2
      have hpv : partner κ.val (e p.1).val = j := by simp [partner, hκu]
      by_cases hb : p.2 = orient p.1
      · simp only [endpt, hb, ↓reduceIte] at hsupp
        cases hτu : τ (e p.1).val with
        | none => simp [PartialAssignment.mem_support_iff, hτu] at hsupp
        | some a =>
          have ha := hagree _ (some j) a hκu hτu
          exact hnotτ (mem_lonelyLowSet_iff.mpr ⟨j, ha ▸ hτu, hlt⟩)
      · simp only [endpt, hb, ↓reduceIte, hpv] at hsupp
        have hκj : κ.val j = some (some (e p.1).val) := (hκp.2.2 _ j).mp hκu
        cases hτj : τ j with
        | none => simp [PartialAssignment.mem_support_iff, hτj] at hsupp
        | some a =>
          have ha := hagree j (some (e p.1).val) a hκj hτj
          have hτu : τ (e p.1).val = some (some j) := (hτp.2.2 j (e p.1).val).mp (ha ▸ hτj)
          exact hnotτ (mem_lonelyLowSet_iff.mpr ⟨j, hτu, hlt⟩)
    let emb : (Fin m × Bool) ↪ Free :=
      { toFun := fun p ↦ ⟨endpt p, hendpt_free p⟩
        inj' := fun p₁ p₂ heq ↦ by
          have hval : endpt p₁ = endpt p₂ := congrArg Subtype.val heq
          have hlow_min : ∀ p : Fin m × Bool,
              min (endpt p) (partner κ.val (endpt p)) = (e p.1).val := fun p ↦ by
            obtain ⟨j, hκu, hlt⟩ :=
              mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e p.1).property).1
            have hp1 : partner κ.val (e p.1).val = j := by simp [partner, hκu]
            have hκj : κ.val j = some (some (e p.1).val) := (hκp.2.2 _ j).mp hκu
            have hp2 : partner κ.val j = (e p.1).val := by simp [partner, hκj]
            by_cases hb : p.2 = orient p.1
            · simp only [endpt, hb, ↓reduceIte, hp1]
              exact min_eq_left (le_of_lt hlt)
            · simp only [endpt, hb, ↓reduceIte, hp1, hp2]
              exact min_eq_right (le_of_lt hlt)
          have h12 : (e p₁.1).val = (e p₂.1).val := by
            rw [← hlow_min p₁, ← hlow_min p₂, hval]
          have ha : p₁.1 = p₂.1 := e.injective (Subtype.ext h12)
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          dsimp only at ha hval
          subst ha
          obtain ⟨j, hκu, hlt⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e a₁).property).1
          have hp1 : partner κ.val (e a₁).val = j := by simp [partner, hκu]
          have hne : (e a₁).val ≠ j := ne_of_lt hlt
          simp only [endpt, hp1] at hval
          by_cases h1 : b₁ = orient a₁ <;> by_cases h2 : b₂ = orient a₁
          · exact Prod.ext rfl (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceIte] at hval; exact False.elim (hne hval)
          · simp only [h1, h2, ↓reduceIte] at hval; exact False.elim (hne hval.symm)
          · cases b₁ <;> cases b₂ <;> cases ho : orient a₁ <;> simp [ho] at h1 h2 ⊢ }
    (C, emb)
  let fromRHS : RHS → Labeled := fun ⟨C, f⟩ ↦
    have hCm : C.val.card + m = k := by rw [C.property.2]; omega
    have hp := lonelyBuildPA_props hτp C.property.1 hCm f
    have hκp := (mem_lonelyP_iff.mp hp.1).1
    have h2c : ((lonelyBuildPA τ C.val f).support ∩ τ.support).card = 2 * (r - l) := by
      rw [← lonely_inter_low_card hκp hτp hp.2.1, hp.2.2.1, C.property.2]
    let κ : Stratum := ⟨lonelyBuildPA τ C.val f, hp.1, hp.2.1, h2c⟩
    let minF (a : Fin m) : Fin (2 * N + 1) := min (f (a, false)).val (f (a, true)).val
    have hmin_mem : ∀ a : Fin m, minF a ∈ lonelyLowSet κ.val \ lonelyLowSet τ := fun a ↦ by
      rw [hp.2.2.2]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hmin_inj : Function.Injective minF := fun a₁ a₂ heq ↦ by
      rcases min_choice (f (a₁, false)).val (f (a₁, true)).val with h1 | h1 <;>
        rcases min_choice (f (a₂, false)).val (f (a₂, true)).val with h2 | h2
      · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
      · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
      · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
      · exact congrArg Prod.fst (f.injective (Subtype.ext (h1.symm.trans (heq.trans h2))))
    let e : Fin m ≃ { x : Fin (2 * N + 1) // x ∈ lonelyLowSet κ.val \ lonelyLowSet τ } :=
      { toFun := fun a ↦ ⟨minF a, hmin_mem a⟩
        invFun := fun x ↦
          have hex : ∃ a : Fin m, minF a = x.val := by
            have hx' : x.val ∈ Finset.univ.image minF := hp.2.2.2 ▸ x.property
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx'
            exact ⟨a, ha⟩
          hex.choose
        left_inv := fun a ↦ by
          dsimp only
          have hex : ∃ a' : Fin m, minF a' = minF a := ⟨a, rfl⟩
          exact hmin_inj hex.choose_spec
        right_inv := fun x ↦ by
          dsimp only
          have hex : ∃ a : Fin m, minF a = x.val := by
            have hx' : x.val ∈ Finset.univ.image minF := hp.2.2.2 ▸ x.property
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx'
            exact ⟨a, ha⟩
          exact Subtype.ext hex.choose_spec }
    let orient : Fin m → Bool := fun a ↦ decide ((f (a, true)).val < (f (a, false)).val)
    ⟨κ, e, orient⟩
  have hto_snd : ∀ (L : Labeled) (p : Fin m × Bool),
      ((toRHS L).2 p).val =
        if p.2 = L.2.2 p.1 then (L.2.1 p.1).val else partner L.1.val (L.2.1 p.1).val :=
    fun _ _ ↦ rfl
  have hfrom_fst : ∀ (C : TSet) (f : (Fin m × Bool) ↪ Free) (a : Fin m),
      ((fromRHS (C, f)).2.1 a).val = min (f (a, false)).val (f (a, true)).val :=
    fun _ _ _ ↦ rfl
  have hfrom_snd : ∀ (C : TSet) (f : (Fin m × Bool) ↪ Free) (a : Fin m),
      (fromRHS (C, f)).2.2 a = decide ((f (a, true)).val < (f (a, false)).val) :=
    fun _ _ _ ↦ rfl
  have hEquiv : Labeled ≃ RHS :=
    { toFun := toRHS
      invFun := fromRHS
      left_inv := fun ⟨κ, e, orient⟩ ↦ by
        have hκp := (mem_lonelyP_iff.mp κ.property.1).1
        have hagree := (lonely_consistentOn_iff hκp hτp).mp κ.property.2.1
        set C := (toRHS ⟨κ, e, orient⟩).1
        set emb := (toRHS ⟨κ, e, orient⟩).2
        have hκ_eq : (fromRHS (toRHS ⟨κ, e, orient⟩)).1 = κ := by
          apply Subtype.ext
          change lonelyBuildPA τ C.val emb = κ.val
          funext i
          by_cases hiC : lonelyInC τ C.val i
          · rw [lonelyBuildPA_of_inC emb hiC]
            rcases hiC with hiC' | ⟨a, haC, hτi⟩
            · obtain ⟨j, hκi, _⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_inter.mp hiC').1
              obtain ⟨j₂, hτi, _⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_inter.mp hiC').2
              rw [hκi, hτi, hagree i (some j) (some j₂) hκi hτi]
            · obtain ⟨j, hκa, _⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_inter.mp haC).1
              obtain ⟨j₂, hτa, _⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_inter.mp haC).2
              have hτa' : τ a = some (some i) := (hτp.2.2 i a).mp hτi
              have hji : j = i := by
                have h12 := hagree a (some j) (some j₂) hκa hτa
                have h2i := Option.some.inj (Option.some.inj (hτa.symm.trans hτa'))
                exact Option.some.inj h12 ▸ h2i
              rw [hτi, (hκp.2.2 a i).mp (hji ▸ hκa)]
          · by_cases hex : ∃ p : Fin m × Bool, (emb p).val = i
            · obtain ⟨⟨a, b⟩, rfl⟩ := hex
              rw [lonelyBuildPA_of_emb C.property.1 emb (a, b)]
              obtain ⟨j, hκu, _⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e a).property).1
              have hpu : partner κ.val (e a).val = j := by simp [partner, hκu]
              have hκj : κ.val j = some (some (e a).val) := (hκp.2.2 _ j).mp hκu
              change some (some ((toRHS ⟨κ, e, orient⟩).2 (a, !b)).val) =
                κ.val ((toRHS ⟨κ, e, orient⟩).2 (a, b)).val
              refine (congrArg (fun v ↦ some (some v))
                (hto_snd ⟨κ, e, orient⟩ (a, !b))).trans ?_
              refine Eq.trans ?_ (congrArg κ.val (hto_snd ⟨κ, e, orient⟩ (a, b)).symm)
              dsimp only
              rcases Bool.eq_false_or_eq_true (orient a) with ho | ho <;>
                cases b <;> simp [ho, hpu, hκu, hκj]
            · have hex' : ∀ p : Fin m × Bool, (emb p).val ≠ i := fun p hp ↦ hex ⟨p, hp⟩
              rw [lonelyBuildPA_of_other emb hiC hex']
              cases hκi : κ.val i with
              | none => rfl
              | some v =>
                cases v with
                | none => exact False.elim (hκp.1 i hκi)
                | some j =>
                  exfalso
                  have hne : j ≠ i := fun h ↦ hκp.2.1 i (h ▸ hκi)
                  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h.symm)) with hlt | hlt
                  · have hiL : i ∈ lonelyLowSet κ.val := mem_lonelyLowSet_iff.mpr ⟨j, hκi, hlt⟩
                    by_cases hiτ : i ∈ lonelyLowSet τ
                    · exact hiC (Or.inl (Finset.mem_inter.mpr ⟨hiL, hiτ⟩))
                    · let a := e.symm ⟨i, Finset.mem_sdiff.mpr ⟨hiL, hiτ⟩⟩
                      have hea : (e a).val = i :=
                        congrArg Subtype.val (e.apply_symm_apply ⟨i, Finset.mem_sdiff.mpr ⟨hiL,
                          hiτ⟩⟩)
                      exact hex' (a, orient a)
                        ((hto_snd ⟨κ, e, orient⟩ (a, orient a)).trans (by simp [hea]))
                  · have hκj : κ.val j = some (some i) := (hκp.2.2 i j).mp hκi
                    have hjL : j ∈ lonelyLowSet κ.val := mem_lonelyLowSet_iff.mpr ⟨i, hκj, hlt⟩
                    by_cases hjτ : j ∈ lonelyLowSet τ
                    · obtain ⟨w, hτj, _⟩ := mem_lonelyLowSet_iff.mp hjτ
                      have hwi : w = i := Option.some.inj (hagree j (some i) (some w) hκj hτj).symm
                      have hτi : τ i = some (some j) := (hτp.2.2 j i).mp (hwi ▸ hτj)
                      exact hiC (Or.inr ⟨j, Finset.mem_inter.mpr ⟨hjL, hjτ⟩, hτi⟩)
                    · let a := e.symm ⟨j, Finset.mem_sdiff.mpr ⟨hjL, hjτ⟩⟩
                      have hea : (e a).val = j :=
                        congrArg Subtype.val (e.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨hjL,
                          hjτ⟩⟩)
                      have hpj : partner κ.val (e a).val = i := by rw [hea]; simp [partner, hκj]
                      have hnb : (!orient a) ≠ orient a := by cases orient a <;> simp
                      exact hex' (a, !orient a)
                        ((hto_snd ⟨κ, e, orient⟩ (a, !orient a)).trans (by simp [hnb, hpj]))
        refine Sigma.ext hκ_eq ?_
        have hheq : ∀ (κ' : Stratum)
            (p' : (Fin m ≃ { x : Fin (2 * N + 1) // x ∈ lonelyLowSet κ'.val \ lonelyLowSet τ })
              × (Fin m → Bool)),
            κ' = κ →
            (∀ a : Fin m, (p'.1 a).val = (e a).val) →
            (∀ a : Fin m, p'.2 a = orient a) →
            HEq p' (e, orient) := by
          rintro _ ⟨e', o'⟩ rfl he ho
          exact heq_of_eq (Prod.ext (Equiv.ext fun a ↦ Subtype.ext (he a)) (funext ho))
        refine hheq _ _ hκ_eq (fun a ↦ ?_) (fun a ↦ ?_)
        · obtain ⟨j, hκu, hlt⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e a).property).1
          have hpu : partner κ.val (e a).val = j := by simp [partner, hκu]
          refine (hfrom_fst C emb a).trans ?_
          refine (congrArg₂ min (hto_snd ⟨κ, e, orient⟩ (a, false))
            (hto_snd ⟨κ, e, orient⟩ (a, true))).trans ?_
          dsimp only
          have hlt' : (e a).val < j := hlt
          rcases Bool.eq_false_or_eq_true (orient a) with ho | ho <;>
            simp only [ho, ↓reduceIte, reduceCtorEq, hpu]
          · exact min_eq_right (le_of_lt hlt')
          · exact min_eq_left (le_of_lt hlt')
        · obtain ⟨j, hκu, hlt⟩ := mem_lonelyLowSet_iff.mp (Finset.mem_sdiff.mp (e a).property).1
          have hpu : partner κ.val (e a).val = j := by simp [partner, hκu]
          refine (hfrom_snd C emb a).trans ?_
          refine (congrArg₂ (fun x y : Fin (2 * N + 1) ↦ decide (x < y))
            (hto_snd ⟨κ, e, orient⟩ (a, true))
            (hto_snd ⟨κ, e, orient⟩ (a, false))).trans ?_
          dsimp only
          have hlt' : (e a).val < j := hlt
          rcases Bool.eq_false_or_eq_true (orient a) with ho | ho <;>
            simp only [ho, ↓reduceIte, reduceCtorEq, hpu]
          · exact decide_eq_true hlt'
          · exact decide_eq_false (not_lt_of_ge (le_of_lt hlt'))
      right_inv := fun ⟨C, f⟩ ↦ by
        have hCm : C.val.card + m = k := by rw [C.property.2]; omega
        have hp := lonelyBuildPA_props hτp C.property.1 hCm f
        apply Prod.ext
        · exact Subtype.ext hp.2.2.1
        · apply Function.Embedding.ext
          rintro ⟨a, b⟩
          apply Subtype.ext
          refine (hto_snd (fromRHS (C, f)) (a, b)).trans ?_
          rw [hfrom_fst, hfrom_snd]
          change (if b = decide ((f (a, true)).val < (f (a, false)).val) then
              min (f (a, false)).val (f (a, true)).val
            else partner (lonelyBuildPA τ C.val f)
              (min (f (a, false)).val (f (a, true)).val)) = (f (a, b)).val
          have hne : (f (a, false)).val ≠ (f (a, true)).val := fun h ↦ by
            have := congrArg Prod.snd (f.injective (Subtype.ext h)); cases this
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hd : decide ((f (a, true)).val < (f (a, false)).val) = false :=
              decide_eq_false (not_lt_of_ge (le_of_lt hlt))
            have hmin : min (f (a, false)).val (f (a, true)).val = (f (a, false)).val :=
              min_eq_left (le_of_lt hlt)
            have hpart : partner (lonelyBuildPA τ C.val f) (f (a, false)).val =
                (f (a, true)).val := by
              simp [partner, lonelyBuildPA_of_emb C.property.1 f (a, false)]
            rw [hd, hmin]
            cases b <;> simp [hpart]
          · have hd : decide ((f (a, true)).val < (f (a, false)).val) = true :=
              decide_eq_true hlt
            have hmin : min (f (a, false)).val (f (a, true)).val = (f (a, true)).val :=
              min_eq_right (le_of_lt hlt)
            have hpart : partner (lonelyBuildPA τ C.val f) (f (a, true)).val =
                (f (a, false)).val := by
              simp [partner, lonelyBuildPA_of_emb C.property.1 f (a, true)]
            rw [hd, hmin]
            cases b <;> simp [hpart] }
  have hcard_stratum :
      Fintype.card Stratum =
        (cfilter (lonelyP N k) fun κ ↦
          PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
          (κ.support ∩ τ.support).card = 2 * (r - l)).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun κ ↦ by simp [mem_cfilter, and_assoc])
  have hEq := Fintype.card_congr hEquiv
  rw [hcard_L, hcard_R, hcard_stratum] at hEq
  exact hEq

/-- Closed-form stratum cardinality `a_l` for `Lonely` (Figure 4 `arxiv_1.tex:798`),
independent of `τ ∈ lonelyP N r`. -/
theorem lonely_stratum_card {N r k l : ℕ} (hlr : l ≤ r) (hlk : r - l ≤ k)
    {τ : (lonelyInst N).PA} (hτ : τ ∈ lonelyP N r) :
    (cfilter (lonelyP N k) fun κ ↦
      PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
      (κ.support ∩ τ.support).card = 2 * (r - l)).card =
    (r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * (k - (r - l)))) /
      ((k - (r - l)).factorial * 2 ^ (k - (r - l))) := by
  have hm := lonely_stratum_card_mul hlr hlk hτ
  have hpos : 0 < (k - (r - l)).factorial * 2 ^ (k - (r - l)) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)
  rw [← hm, Nat.mul_div_cancel _ hpos]

/-- Public counterexample witnessing the typo in Appendix C (`arxiv_1.tex:913, 918-919`,
`arXiv:2606.04697`), which writes `2N - 1 - 2r` instead of `2N + 1 - 2r` (compare Figure 4,
`arxiv_1.tex:798`). At `N = 2, r = 1, k = 1, l = 1` with `τ ∈ lonelyP 2 1`, the true stratum
cardinality is `3` (any single pair among the 3 free vertices), whereas the printed formula
`C(r, l) * C(2N - 1 - 2r, 2(k - (r - l))) * (2(k - (r - l)) - 1)!!` evaluates to `0`. -/
theorem appendix_c_lonely_formula_counterexample :
    ∃ τ : (lonelyInst 2).PA,
      τ ∈ lonelyP 2 1 ∧
      (cfilter (lonelyP 2 1) fun κ ↦
        PartialAssignment.ConsistentOn (lonelyHard 2) κ τ ∧
        (κ.support ∩ τ.support).card = 2 * (1 - 1)).card = 3 ∧
      (1 : ℕ).choose 1 * (2 * 2 - 1 - 2 * 1).choose (2 * (1 - (1 - 1))) * 1 = 0 ∧
      (cfilter (lonelyP 2 1) fun κ ↦
        PartialAssignment.ConsistentOn (lonelyHard 2) κ τ ∧
        (κ.support ∩ τ.support).card = 2 * (1 - 1)).card ≠
      (1 : ℕ).choose 1 * (2 * 2 - 1 - 2 * 1).choose (2 * (1 - (1 - 1))) * 1 := by
  have hu := lonely_uniformExtension (N := 2) (k := 1) (by omega)
  obtain ⟨_, ⟨τ, hτ⟩, _⟩ := hu
  have htrue := lonely_stratum_card (N := 2) (r := 1) (k := 1) (l := 1)
    (by omega) (by omega) hτ
  have hval :
      (1 : ℕ).choose 1 * (2 * 2 + 1 - 2 * 1).descFactorial (2 * (1 - (1 - 1))) /
        ((1 - (1 - 1)).factorial * 2 ^ (1 - (1 - 1))) = 3 := by decide
  rw [hval] at htrue
  refine ⟨τ, hτ, htrue, by decide, ?_⟩
  rw [htrue]
  decide

/-- Exact Appendix C step identity in `ℕ` (`arxiv_1.tex:917-925`, repaired with `2N + 1 - 2r`):
`a(l + 1) * ((l + 1) * (m + 1)) = a(l) * ((r - l) * (2 * (s - l) + 1) * (s - l))`. -/
theorem lonely_appendix_c_step_nat {N r s l : ℕ} (hl : l < r) (hrs : r ≤ s)
    (hsr : s + r ≤ N) {τ : (lonelyInst N).PA} (hτ : τ ∈ lonelyP N r) :
    let k := N - s
    let a : ℕ → ℕ := fun j ↦
      (cfilter (lonelyP N k) fun κ ↦
        PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
        (κ.support ∩ τ.support).card = 2 * (r - j)).card
    a (l + 1) * ((l + 1) * (k - (r - l) + 1)) =
      a l * ((r - l) * (2 * (s - l) + 1) * (s - l)) := by
  intro k a
  let m := k - (r - l)
  have hm1 : k - (r - (l + 1)) = m + 1 := by omega
  have h0 := lonely_stratum_card_mul (k := k) (l := l) (by omega) (by omega) hτ
  have h1 := lonely_stratum_card_mul (k := k) (l := l + 1) (by omega) (by omega) hτ
  rw [hm1] at h1
  have hdesc :
      (2 * N + 1 - 2 * r).descFactorial (2 * (m + 1)) =
        (2 * N + 1 - 2 * r).descFactorial (2 * m) * ((2 * (s - l) + 1) * (2 * (s - l))) := by
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hsub1 : 2 * N + 1 - 2 * r - 2 * m = 2 * (s - l) + 1 := by omega
    have hsub2 : 2 * N + 1 - 2 * r - (2 * m + 1) = 2 * (s - l) := by omega
    rw [hsub1, hsub2]
    ring
  have hch : r.choose (l + 1) * (l + 1) = r.choose l * (r - l) := Nat.choose_succ_right_eq r l
  have hfac : (m + 1).factorial * 2 ^ (m + 1) = (m + 1) * 2 * (m.factorial * 2 ^ m) := by
    rw [Nat.factorial_succ, pow_succ]; ring
  have hmul :
      (a (l + 1) * ((l + 1) * (m + 1))) * (2 * (m.factorial * 2 ^ m)) =
        (a l * ((r - l) * (2 * (s - l) + 1) * (s - l))) * (2 * (m.factorial * 2 ^ m)) := by
    have hL :
        (a (l + 1) * ((l + 1) * (m + 1))) * (2 * (m.factorial * 2 ^ m)) =
          (a (l + 1) * ((m + 1).factorial * 2 ^ (m + 1))) * (l + 1) := by
      rw [hfac]; ring
    have h0' : a l * (m.factorial * 2 ^ m) =
        r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * m) := h0
    have h1' : a (l + 1) * ((m + 1).factorial * 2 ^ (m + 1)) =
        r.choose (l + 1) * (2 * N + 1 - 2 * r).descFactorial (2 * (m + 1)) := h1
    rw [hL, h1', hdesc]
    calc
      r.choose (l + 1) *
          ((2 * N + 1 - 2 * r).descFactorial (2 * m) * ((2 * (s - l) + 1) * (2 * (s - l)))) *
          (l + 1)
          = (r.choose (l + 1) * (l + 1)) * (2 * N + 1 - 2 * r).descFactorial (2 * m) *
              ((2 * (s - l) + 1) * (2 * (s - l))) := by ring
      _ = (r.choose l * (r - l)) * (2 * N + 1 - 2 * r).descFactorial (2 * m) *
              ((2 * (s - l) + 1) * (2 * (s - l))) := by rw [hch]
      _ = (r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * m)) *
              ((r - l) * (2 * (s - l) + 1) * (s - l) * 2) := by ring
      _ = (a l * (m.factorial * 2 ^ m)) *
              ((r - l) * (2 * (s - l) + 1) * (s - l) * 2) := by rw [← h0']
      _ = (a l * ((r - l) * (2 * (s - l) + 1) * (s - l))) *
              (2 * (m.factorial * 2 ^ m)) := by ring
  have hpos : 0 < 2 * (m.factorial * 2 ^ m) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos m) (pow_pos (by omega) m))
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Elementary Appendix C step bound in `ℕ` (`arxiv_1.tex:926-930`):
`a(l + 1) * (N - s - r + 1) ≤ a(l) * (3 * r * s^2)`. -/
theorem lonely_appendix_c_step {N r s l : ℕ} (hl : l < r) (hrs : r ≤ s) (hsr : s + r ≤ N)
    {τ : (lonelyInst N).PA} (hτ : τ ∈ lonelyP N r) :
    let k := N - s
    let a : ℕ → ℕ := fun j ↦
      (cfilter (lonelyP N k) fun κ ↦
        PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
        (κ.support ∩ τ.support).card = 2 * (r - j)).card
    a (l + 1) * (N - s - r + 1) ≤ a l * (3 * r * s ^ 2) := by
  intro k a
  have hstep := lonely_appendix_c_step_nat hl hrs hsr hτ
  have hden : N - s - r + 1 ≤ (l + 1) * (k - (r - l) + 1) := by
    have h1 : N - s - r + 1 ≤ k - (r - l) + 1 := by omega
    have h2 : k - (r - l) + 1 ≤ (l + 1) * (k - (r - l) + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans h2
  have hnum : (r - l) * (2 * (s - l) + 1) * (s - l) ≤ 3 * r * s ^ 2 := by
    have hsl : 1 ≤ s - l := by omega
    have h2s : 2 * (s - l) + 1 ≤ 3 * s := by omega
    have hrl : r - l ≤ r := Nat.sub_le r l
    have hsl2 : s - l ≤ s := Nat.sub_le s l
    calc
      (r - l) * (2 * (s - l) + 1) * (s - l) ≤ r * (3 * s) * s :=
        Nat.mul_le_mul (Nat.mul_le_mul hrl h2s) hsl2
      _ = 3 * r * s ^ 2 := by ring
  calc
    a (l + 1) * (N - s - r + 1) ≤ a (l + 1) * ((l + 1) * (k - (r - l) + 1)) :=
      Nat.mul_le_mul_left _ hden
    _ = a l * ((r - l) * (2 * (s - l) + 1) * (s - l)) := hstep
    _ ≤ a l * (3 * r * s ^ 2) := Nat.mul_le_mul_left _ hnum

/-! ### Condition (2d): Tiling Bound for `Lonely` -/

/-- Refining a full-pair partial assignment `τ ∈ lonelyP N r` inside an extending hard input
`x ∈ lonelyHard N` to `κ ∈ lonelyP N k` whenever `r ≤ k ≤ N`. -/
private theorem lonely_fullPair_exists_refine {N r k : ℕ} {τ : (lonelyInst N).PA}
    {x : (lonelyInst N).Input} (hx : x ∈ lonelyHard N) (hτ : τ ∈ lonelyP N r)
    (hrk : r ≤ k) (hkN : k ≤ N) (hext : PartialAssignment.Extends x τ) :
    ∃ κ ∈ lonelyP N k, PartialAssignment.ExtendsPA κ τ ∧ PartialAssignment.Extends x κ := by
  classical
  rcases eq_or_lt_of_le hrk with rfl | hlt
  · exact ⟨τ, hτ, PartialAssignment.extendsPA_refl τ, hext⟩
  have hτp := (mem_lonelyP_iff.mp hτ).1
  have hτs := (mem_lonelyP_iff.mp hτ).2
  have hτL : (lonelyLowSet τ).card = r := by
    have := card_lonelyLowSet hτp; rw [hτs] at this; omega
  let ρ' : (lonelyInst N).PA := fun i ↦ if i ∈ lonelyLowSet τ then τ i else none
  have hρ'_supp : ρ'.support = lonelyLowSet τ := by
    ext i
    simp only [PartialAssignment.mem_support_iff, ρ']
    by_cases hi : i ∈ lonelyLowSet τ
    · obtain ⟨j, hτi, _⟩ := mem_lonelyLowSet_iff.mp hi
      simp [hi, hτi]
    · simp [hi]
  have hρ'_sz : ρ'.size ≤ k := by
    rw [PartialAssignment.size_eq_card_support, hρ'_supp, hτL]; omega
  have hxρ' : PartialAssignment.Extends x ρ' := by
    rw [PartialAssignment.extends_iff]
    intro i a hρi
    simp only [ρ'] at hρi
    split_ifs at hρi with hi
    exact PartialAssignment.extends_iff.mp hext i a hρi
  have hnw : ¬ (lonelyInst N).IsWitnessing ρ' := by
    rintro ⟨o, ho⟩
    by_cases hxo : x o = none
    · have hfree_card : (Finset.univ \ τ.support).card = 2 * N + 1 - 2 * r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          ← PartialAssignment.size_eq_card_support, hτs]
      have hcard_er : ((Finset.univ \ τ.support).erase o).card ≥ 1 := by
        have hge : (Finset.univ \ τ.support).card - 1 ≤ ((Finset.univ \ τ.support).erase o).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ τ.support).erase o).card)
      have huo : u ≠ o := (Finset.mem_erase.mp hu).1
      have hu_free : u ∉ τ.support := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).2
      have ho_free : o ∉ τ.support := fun hm ↦ by
        cases hτo : τ o with
        | none => rw [PartialAssignment.mem_support_iff, hτo] at hm; simp at hm
        | some a =>
          have ha := PartialAssignment.extends_iff.mp hext o a hτo
          cases a with
          | none => exact hτp.1 o hτo
          | some j => rw [hxo] at ha; cases ha
      let z : (lonelyInst N).Input := fun i ↦
        if i = o then some u else if i = u then some o else x i
      have hz_ext : PartialAssignment.Extends z ρ' := by
        rw [PartialAssignment.extends_iff]
        intro i a hρi
        have hiS : i ∈ τ.support := by
          have hiL : i ∈ lonelyLowSet τ := by
            rw [← hρ'_supp, PartialAssignment.mem_support_iff, hρi]; simp
          obtain ⟨j, hτi, _⟩ := mem_lonelyLowSet_iff.mp hiL
          exact PartialAssignment.mem_support_iff.mpr (by simp [hτi])
        have hio : i ≠ o := fun h ↦ ho_free (h ▸ hiS)
        have hiu : i ≠ u := fun h ↦ hu_free (h ▸ hiS)
        simp only [z, hio, hiu, ↓reduceIte]
        exact PartialAssignment.extends_iff.mp hxρ' i a hρi
      have hrel := ho z hz_ext
      have hzo : z o = some u := by simp [z]
      have hzu : z u = some o := by simp [z, huo]
      rw [lonelyInst_rel_some hzo] at hrel
      rcases hrel with h1 | h2
      · exact huo h1
      · exact h2 hzu
    · have hrel := ho x hxρ'
      cases hxo' : x o with
      | none => exact hxo hxo'
      | some j =>
        simp only [hxo'] at hrel
        rcases hrel with h1 | h2
        · exact hx.1.2 o (h1 ▸ hxo')
        · exact h2 ((hx.1.1 o j).mp hxo')
  obtain ⟨κ, hκ, hκρ', hxκ⟩ := lonely_exists_refine (r := k) hx hnw hρ'_sz hkN hxρ'
  have hκp := (mem_lonelyP_iff.mp hκ).1
  refine ⟨κ, hκ, PartialAssignment.extendsPA_iff.mpr fun i a hτi ↦ ?_, hxκ⟩
  cases a with
  | none => exact False.elim (hτp.1 i hτi)
  | some j =>
    have hne : j ≠ i := fun h ↦ hτp.2.1 i (h ▸ hτi)
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h.symm)) with hlt' | hlt'
    · have hiL : i ∈ lonelyLowSet τ := mem_lonelyLowSet_iff.mpr ⟨j, hτi, hlt'⟩
      exact PartialAssignment.extendsPA_iff.mp hκρ' i (some j) (by simp [ρ', hiL, hτi])
    · have hτj : τ j = some (some i) := (hτp.2.2 i j).mp hτi
      have hjL : j ∈ lonelyLowSet τ := mem_lonelyLowSet_iff.mpr ⟨i, hτj, hlt'⟩
      have hκj : κ j = some (some i) :=
        PartialAssignment.extendsPA_iff.mp hκρ' j (some i) (by simp [ρ', hjL, hτj])
      exact (hκp.2.2 j i).mp hκj

/-- Condition (2d) for `Lonely` (`arxiv_1.tex:831-843`). -/
theorem lonely_tiling_bound {N r s : ℕ} (hr1 : 1 ≤ r) (hrs : r + 1 ≤ s) (hsr : s + r ≤ N)
    (hη1 : ((3 * r : ℝ) * (s : ℝ) ^ 2) / ((N - s - r + 1 : ℕ) : ℝ) < 1)
    {T : Finset (lonelyInst N).PA} (hT : T ⊆ lonelyP N r) :
    let k := N - s
    let η : ℝ := ((3 * r : ℝ) * (s : ℝ) ^ 2) / ((N - s - r + 1 : ℕ) : ℝ)
    (1 - η) * ((cfilter (lonelyP N k) fun κ ↦
        ∃ τ ∈ T, PartialAssignment.ConsistentOn (lonelyHard N) κ τ).card : ℝ) ≤
      ((cfilter (lonelyP N k) fun κ ↦
        ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
  classical
  intro k η
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ : (lonelyInst N).PA, τ ∈ lonelyP N r := by
    obtain ⟨_, hne, _⟩ := lonely_uniformExtension (N := N) (k := r) (by omega)
    exact hne
  let aNat : ℕ → ℕ := fun l ↦
    (r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * (k - (r - l)))) /
      ((k - (r - l)).factorial * 2 ^ (k - (r - l)))
  have ha_eq : ∀ {τ : (lonelyInst N).PA} (hτ : τ ∈ lonelyP N r) {l : ℕ} (hl : l ≤ r),
      (cfilter (lonelyP N k) fun κ ↦
        PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
        (κ.support ∩ τ.support).card = 2 * (r - l)).card = aNat l :=
    fun {_} hτ {_} hl ↦ lonely_stratum_card hl (by omega) hτ
  have ha_pos : ∀ {l : ℕ}, l ≤ r → 0 < aNat l := fun {l} hl ↦ by
    have hm := lonely_stratum_card_mul (k := k) (l := l) hl (by omega) hτ₀
    rw [ha_eq hτ₀ hl] at hm
    have hrhs_pos :
        0 < r.choose l * (2 * N + 1 - 2 * r).descFactorial (2 * (k - (r - l))) := by
      refine Nat.mul_pos (Nat.choose_pos hl) ?_
      rw [Nat.descFactorial_pos]
      omega
    by_contra h0
    have hzero : aNat l = 0 := by omega
    rw [hzero, zero_mul] at hm
    omega
  have ha0_pos : 0 < aNat 0 := ha_pos (Nat.zero_le r)
  have ha1_pos : 0 < aNat 1 := ha_pos hr1
  let totalNat : ℕ := ∑ l ∈ Finset.range (r + 1), aNat l
  let γ : ℝ := (totalNat : ℝ) / (aNat 0 : ℝ)
  have hγ_gt : 1 < γ := by
    have hsum_gt : aNat 0 < totalNat := by
      have hge : aNat 0 + aNat 1 ≤ totalNat := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp only [Finset.mem_range]; omega
        calc
          aNat 0 + aNat 1 = ∑ l ∈ ({0, 1} : Finset ℕ), aNat l := by simp
          _ ≤ totalNat := Finset.sum_le_sum_of_subset hsub
      omega
    exact (one_lt_div (Nat.cast_pos.mpr ha0_pos)).mpr (Nat.cast_lt.mpr hsum_gt)
  have hden_pos : (0 : ℝ) < ((N - s - r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - s - r + 1)
  have hγ_le : γ ≤ 1 / (1 - η) := by
    have hstep : ∀ l < r, (aNat (l + 1) : ℝ) ≤ η * (aNat l : ℝ) := fun l hl ↦ by
      have hst := lonely_appendix_c_step (l := l) hl (by omega) hsr hτ₀
      dsimp only at hst
      rw [ha_eq hτ₀ (by omega), ha_eq hτ₀ (by omega)] at hst
      have hstR : (aNat (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ) ≤
          (aNat l : ℝ) * ((3 * r : ℝ) * (s : ℝ) ^ 2) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr hst
      rw [show η * (aNat l : ℝ) =
          ((aNat l : ℝ) * ((3 * r : ℝ) * (s : ℝ) ^ 2)) / ((N - s - r + 1 : ℕ) : ℝ) by
            simp only [η]; ring]
      exact (le_div_iff₀ hden_pos).mpr hstR
    have hsum_le : (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - η) := by
      rw [Nat.cast_sum]
      exact geom_ratio_sum_le (Nat.cast_nonneg _) (by positivity) hη1 hstep
    have ha0R : (0 : ℝ) < (aNat 0 : ℝ) := Nat.cast_pos.mpr ha0_pos
    rw [show γ = (totalNat : ℝ) / (aNat 0 : ℝ) from rfl, div_le_iff₀ ha0R]
    calc
      (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - η) := hsum_le
      _ = 1 / (1 - η) * (aNat 0 : ℝ) := by ring
  have htile :
      ((cfilter (lonelyP N k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (lonelyHard N) κ τ).card : ℝ) ≤
        γ * ((cfilter (lonelyP N k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
    refine tiling_optimality hγ_gt ?_ ?_ ?_ hT
    · intro τ hτ x hx hxt
      exact lonely_fullPair_exists_refine hx hτ (by omega) (by omega) hxt
    · intro τ hτ
      have hτp := (mem_lonelyP_iff.mp hτ).1
      have hτs := (mem_lonelyP_iff.mp hτ).2
      have hV₀_eq :
          cfilter (lonelyP N k) (fun κ ↦ PartialAssignment.ExtendsPA κ τ) =
          cfilter (lonelyP N k) (fun κ ↦
            PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
              (κ.support ∩ τ.support).card = 2 * (r - 0)) := by
        ext κ
        simp only [mem_cfilter, Nat.sub_zero]
        constructor
        · rintro ⟨hκ, hext⟩
          have hκp := (mem_lonelyP_iff.mp hκ).1
          obtain ⟨x, hxHard, hxk⟩ := lonely_exists_hard_extends hκp
          have hsub : τ.support ⊆ κ.support := PartialAssignment.support_subset_of_extendsPA hext
          refine ⟨hκ, PartialAssignment.consistentOn_iff.mpr
            ⟨x, hxHard, hxk, PartialAssignment.extends_of_extendsPA hxk hext⟩, ?_⟩
          rw [Finset.inter_eq_right.mpr hsub, ← PartialAssignment.size_eq_card_support, hτs]
        · rintro ⟨hκ, hcons, hcard⟩
          have hκp := (mem_lonelyP_iff.mp hκ).1
          have hsub : τ.support ⊆ κ.support :=
            Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [← PartialAssignment.size_eq_card_support, hτs]; omega))
          have hagree := (lonely_consistentOn_iff hκp hτp).mp hcons
          refine ⟨hκ, PartialAssignment.extendsPA_iff.mpr fun i a hτi ↦ ?_⟩
          have hiκ : i ∈ κ.support := hsub (PartialAssignment.mem_support_iff.mpr (by simp [hτi]))
          cases hκi : κ i with
          | none => rw [PartialAssignment.mem_support_iff, hκi] at hiκ; simp at hiκ
          | some b => rw [hagree i b a hκi hτi]
      have hcard_ext :
          (cfilter (lonelyP N k) fun κ ↦ PartialAssignment.ExtendsPA κ τ).card = aNat 0 := by
        rw [hV₀_eq]
        exact ha_eq hτ (Nat.zero_le r)
      have hcard_cons :
          (cfilter (lonelyP N k) fun κ ↦
            PartialAssignment.ConsistentOn (lonelyHard N) κ τ).card = totalNat := by
        have hpart :
            cfilter (lonelyP N k) (fun κ ↦
              PartialAssignment.ConsistentOn (lonelyHard N) κ τ) =
            (Finset.range (r + 1)).biUnion fun l ↦
              cfilter (lonelyP N k) fun κ ↦
                PartialAssignment.ConsistentOn (lonelyHard N) κ τ ∧
                  (κ.support ∩ τ.support).card = 2 * (r - l) := by
          ext κ
          simp only [mem_cfilter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hκ, hcons⟩
            have hκp := (mem_lonelyP_iff.mp hκ).1
            have h2c := lonely_inter_low_card hκp hτp hcons
            have hle : (lonelyLowSet κ ∩ lonelyLowSet τ).card ≤ r := by
              have hτL : (lonelyLowSet τ).card = r := by
                have := card_lonelyLowSet hτp; rw [hτs] at this; omega
              rw [← hτL]; exact Finset.card_le_card Finset.inter_subset_right
            exact ⟨r - (lonelyLowSet κ ∩ lonelyLowSet τ).card, by omega, hκ, hcons, by omega⟩
          · rintro ⟨_, _, hκ, hcons, _⟩
            exact ⟨hκ, hcons⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun l hl ↦
            ha_eq hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        · intro l₁ hl₁ l₂ hl₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro κ h1 h2
          have h1' := (mem_cfilter.mp h1).2.2
          have h2' := (mem_cfilter.mp h2).2.2
          have hl₁' : l₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
          have hl₂' : l₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
          omega
      have ha0R : (aNat 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0_pos)
      rw [hcard_cons, hcard_ext]
      simp only [γ]
      field_simp [ha0R]
    · intro τ hτ
      have hτp := (mem_lonelyP_iff.mp hτ).1
      have hτs := (mem_lonelyP_iff.mp hτ).2
      let V₀ : Finset { κ // κ ∈ lonelyP N k } :=
        cfilter Finset.univ fun κ ↦ PartialAssignment.ExtendsPA κ.val τ
      let Adj : { κ // κ ∈ lonelyP N k } → { κ // κ ∈ lonelyP N k } → Prop :=
        fun κ₁ κ₂ ↦ PartialAssignment.ConsistentOn (lonelyHard N) κ₁.val κ₂.val
      let Vk : Fin r → Finset { κ // κ ∈ lonelyP N k } := fun j ↦
        cfilter Finset.univ fun κ ↦
          PartialAssignment.ConsistentOn (lonelyHard N) κ.val τ ∧
            (κ.val.support ∩ τ.support).card = 2 * (r - (j.val + 1))
      have hdeg₀ : ∀ j : Fin r, ∃ d : ℕ, ∀ v ∈ V₀,
          ((Vk j).filter fun w ↦ Adj v w).card = d := by
        intro j
        refine exists_const_deg_of_transitive fun v₁ hv₁ v₂ hv₂ ↦ ?_
        have hv₁_ext : PartialAssignment.ExtendsPA v₁.val τ := (mem_cfilter.mp hv₁).2
        have hv₂_ext : PartialAssignment.ExtendsPA v₂.val τ := (mem_cfilter.mp hv₂).2
        have hv₁p := (mem_lonelyP_iff.mp v₁.property).1
        have hv₂p := (mem_lonelyP_iff.mp v₂.property).1
        obtain ⟨x₁, hx₁, hxv₁⟩ := lonely_exists_hard_extends hv₁p
        obtain ⟨x₂, hx₂, hxv₂⟩ := lonely_exists_hard_extends hv₂p
        have hc₁ : PartialAssignment.ConsistentOn (lonelyHard N) v₁.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₁, hx₁, hxv₁, PartialAssignment.extends_of_extendsPA hxv₁ hv₁_ext⟩
        have hc₂ : PartialAssignment.ConsistentOn (lonelyHard N) v₂.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₂, hx₂, hxv₂, PartialAssignment.extends_of_extendsPA hxv₂ hv₂_ext⟩
        have hsub₁ : τ.support ⊆ v₁.val.support :=
          PartialAssignment.support_subset_of_extendsPA hv₁_ext
        have hsub₂ : τ.support ⊆ v₂.val.support :=
          PartialAssignment.support_subset_of_extendsPA hv₂_ext
        have hl₁ : (v₁.val.support ∩ τ.support).card = 2 * r := by
          rw [Finset.inter_eq_right.mpr hsub₁, ← PartialAssignment.size_eq_card_support, hτs]
        have hl₂ : (v₂.val.support ∩ τ.support).card = 2 * r := by
          rw [Finset.inter_eq_right.mpr hsub₂, ← PartialAssignment.size_eq_card_support, hτs]
        obtain ⟨σ, hfix, hmap⟩ :=
          exists_stab_perm_lonely hτ v₁.property v₂.property hc₁ hc₂ hl₁ hl₂
        let e : { κ // κ ∈ lonelyP N k } ≃ { κ // κ ∈ lonelyP N k } :=
          Equiv.subtypeEquiv (lonelyActPA σ) fun κ ↦ (lonelyActPA_mem_lonelyP_iff σ κ).symm
        refine ⟨e, fun u w ↦ lonelyAct_consistentOn_iff σ u.val w.val, fun w ↦ ?_,
          Subtype.ext hmap⟩
        simp only [Vk, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
        have hcons : PartialAssignment.ConsistentOn (lonelyHard N) (lonelyActPA σ w.val) τ ↔
            PartialAssignment.ConsistentOn (lonelyHard N) w.val τ := by
          conv_lhs => rw [← hfix]
          exact lonelyAct_consistentOn_iff σ w.val τ
        have hinter : ((lonelyActPA σ w.val).support ∩ τ.support).card =
            (w.val.support ∩ τ.support).card := by
          have hτu : τ.support = τ.support.map σ.toEmbedding := by
            rw [← lonelyActPA_support σ τ, hfix]
          conv_lhs =>
            rw [lonelyActPA_support σ w.val, hτu, ← Finset.map_inter, Finset.card_map]
        rw [hcons, hinter]
      have hdeg₁ : ∀ j : Fin r, ∃ d : ℕ, 0 < d ∧ ∀ w ∈ Vk j,
          (V₀.filter fun v ↦ Adj w v).card = d := by
        intro j
        refine exists_pos_const_deg_of_transitive (fun w₁ hw₁ w₂ hw₂ ↦ ?_) (fun w hw ↦ ?_)
        · have hw₁' := (mem_cfilter.mp hw₁).2
          have hw₂' := (mem_cfilter.mp hw₂).2
          obtain ⟨σ, hfix, hmap⟩ := exists_stab_perm_lonely hτ
            w₁.property w₂.property hw₁'.1 hw₂'.1 hw₁'.2 hw₂'.2
          let e : { κ // κ ∈ lonelyP N k } ≃ { κ // κ ∈ lonelyP N k } :=
            Equiv.subtypeEquiv (lonelyActPA σ) fun κ ↦ (lonelyActPA_mem_lonelyP_iff σ κ).symm
          refine ⟨e, fun u v ↦ lonelyAct_consistentOn_iff σ u.val v.val, fun v ↦ ?_,
            Subtype.ext hmap⟩
          simp only [V₀, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
          conv_lhs => rw [← hfix]
          exact lonelyAct_extendsPA_iff σ v.val τ
        · obtain ⟨x, hxHard, hxw, hxt⟩ :=
            PartialAssignment.consistentOn_iff.mp (mem_cfilter.mp hw).2.1
          obtain ⟨v, hvP₂, hvτ, hxv⟩ :=
            lonely_fullPair_exists_refine (k := k) hxHard hτ (by omega) (by omega) hxt
          exact ⟨⟨v, hvP₂⟩, mem_cfilter.mpr ⟨Finset.mem_univ _, hvτ⟩,
            PartialAssignment.consistentOn_iff.mpr ⟨x, hxHard, hxw, hxv⟩⟩
      refine ⟨r, Vk, fun j ↦ (hdeg₀ j).choose, fun j ↦ (hdeg₁ j).choose, ?_, ?_,
        fun j ↦ (hdeg₁ j).choose_spec.1,
        fun j v hv ↦ by rw [cfilter_eq_filter]; exact (hdeg₀ j).choose_spec v hv,
        fun j w hw ↦ by rw [cfilter_eq_filter]; exact (hdeg₁ j).choose_spec.2 w hw, ?_⟩
      · intro j
        rw [Finset.disjoint_left]
        intro κ h0 hj
        have hext : PartialAssignment.ExtendsPA κ.val τ := (mem_cfilter.mp h0).2
        have hsub : τ.support ⊆ κ.val.support :=
          PartialAssignment.support_subset_of_extendsPA hext
        have hcard : (κ.val.support ∩ τ.support).card = 2 * r := by
          rw [Finset.inter_eq_right.mpr hsub, ← PartialAssignment.size_eq_card_support, hτs]
        have hj' := (mem_cfilter.mp hj).2.2
        omega
      · intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro κ h1 h2
        have hc1 := (mem_cfilter.mp h1).2.2
        have hc2 := (mem_cfilter.mp h2).2.2
        exact hne (Fin.ext (by omega))
      · intro w ⟨v, hv, hadj⟩
        have hv_ext : PartialAssignment.ExtendsPA v.val τ := (mem_cfilter.mp hv).2
        have hw_cons : PartialAssignment.ConsistentOn (lonelyHard N) w.val τ :=
          PartialAssignment.consistentOn_of_extendsPA
            (PartialAssignment.consistentOn_symm hadj) hv_ext
        have hwp := (mem_lonelyP_iff.mp w.property).1
        have h2c := lonely_inter_low_card hwp hτp hw_cons
        have hτL : (lonelyLowSet τ).card = r := by
          have := card_lonelyLowSet hτp; rw [hτs] at this; omega
        have hle : (lonelyLowSet w.val ∩ lonelyLowSet τ).card ≤ r := by
          rw [← hτL]; exact Finset.card_le_card Finset.inter_subset_right
        by_cases hfull : (lonelyLowSet w.val ∩ lonelyLowSet τ).card = r
        · refine Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hsub : τ.support ⊆ w.val.support :=
            Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [← PartialAssignment.size_eq_card_support, hτs]; omega))
          have hagree := (lonely_consistentOn_iff hwp hτp).mp hw_cons
          rw [PartialAssignment.extendsPA_iff]
          intro i a hτi
          have hiw : i ∈ w.val.support :=
            hsub (PartialAssignment.mem_support_iff.mpr (by simp [hτi]))
          cases hwi : w.val i with
          | none => rw [PartialAssignment.mem_support_iff, hwi] at hiw; simp at hiw
          | some b => rw [hagree i b a hwi hτi]
        · let j : Fin r := ⟨r - (lonelyLowSet w.val ∩ lonelyLowSet τ).card - 1, by omega⟩
          refine Or.inr ⟨j, mem_cfilter.mpr ⟨Finset.mem_univ _, hw_cons, ?_⟩⟩
          simp only [j]
          omega
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hle_div :
      ((cfilter (lonelyP N k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (lonelyHard N) κ τ).card : ℝ) ≤
        (1 / (1 - η)) * ((cfilter (lonelyP N k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) :=
    htile.trans (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1η, mul_comm] at hle_div
  exact hle_div

/-! ### Condition (2b): Self-Reducibility Under Restriction for `Lonely` -/

/-- Condition (2b) for `Lonely` (`arxiv_1.tex:771-772`): for any `κ` with
`κ N ∈ lonelyP N (N - ⌊N^{1/4}⌋)` for `N ≥ N₀`, `(lonelyProblem, lonelyHard)` reduces via a
depth-1 isomorphism to `(lonelyProblem.restrict κ, restrictDomain lonelyHard κ)` at `M = N^4`. -/
theorem lonely_reducible_restrict {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {κ : ∀ N, (lonelyProblem.inst N).PA}
    (hκ : ∀ N, N₀ ≤ N → κ N ∈ lonelyP N (N - Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)))) :
    ReducibleOn lonelyProblem (fun N ↦ lonelyHard N)
      (lonelyProblem.restrict κ)
      (fun N ↦ SearchProblemInstance.restrictDomain (lonelyHard N) (κ N)) := by
  classical
  let M : ℕ → ℕ := fun N ↦ N ^ 4
  have hM_ge : ∀ N, N₀ ≤ N → N₀ ≤ M N := fun N hN ↦
    hN.trans (Nat.le_self_pow (by omega) N)
  have hfloor : ∀ N : ℕ, Nat.floor (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = N := fun N ↦ by
    have hpow : (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = (N : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hpow, Nat.floor_natCast]
  have hYne :
      (SearchProblemInstance.restrictDomain (lonelyHard (M N₀)) (κ (M N₀))).Nonempty := by
    have hmem := hκ (M N₀) (hM_ge N₀ le_rfl)
    have hκp := (mem_lonelyP_iff.mp hmem).1
    obtain ⟨x, hxHard, hext⟩ := lonely_exists_hard_extends hκp
    refine ⟨PartialAssignment.unsubst (κ (M N₀)) x, ?_⟩
    change PartialAssignment.subst (κ (M N₀)) (PartialAssignment.unsubst (κ (M N₀)) x) ∈
      lonelyHard (M N₀)
    rw [PartialAssignment.subst_unsubst hext]
    exact hxHard
  have hp_log : IsPolyLog (fun N ↦ max 1 (Nat.log 2 (M N))) := by
    refine (isPolyLog_const 1).max
      (((isPolyLog_const 4).mul (isPolyLog_log.add (isPolyLog_const 1))).mono ?_)
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [M]
    · have hpow : M N < 2 ^ (4 * (Nat.log 2 N + 1)) := by
        have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
        calc
          M N = N ^ 4 := rfl
          _ < (2 ^ (Nat.log 2 N + 1)) ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
          _ = 2 ^ (4 * (Nat.log 2 N + 1)) := by rw [← pow_mul, mul_comm]
      have hMpos : 0 < M N := Nat.pow_pos hN
      exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hMpos)).mpr hpow)
  refine reducibleOn_of_eventually (fun N ↦ lonelyInst_isTotal N)
    (N₀ := N₀) (M := M) (p := fun N ↦ max 1 (Nat.log 2 (M N))) hp_log hYne fun N hN ↦ ?_
  have hMNge : N₀ ≤ M N := hM_ge N hN
  have hmem := hκ (M N) hMNge
  have hκp := (mem_lonelyP_iff.mp hmem).1
  have hκsz : (κ (M N)).size = 2 * (M N - N) := by
    have hsz := (mem_lonelyP_iff.mp hmem).2
    rw [hfloor N] at hsz
    exact hsz
  have hle : N ≤ M N := Nat.le_self_pow (by omega) N
  have hlen : 2 * M N + 1 - (κ (M N)).size = 2 * N + 1 := by omega
  let eCoord : Fin (2 * M N + 1 - (κ (M N)).size) ≃ Fin (2 * N + 1) := finCongr hlen
  let eFree : Fin (2 * N + 1) ≃ { i : Fin (2 * M N + 1) // κ (M N) i = none } :=
    eCoord.symm.trans (PartialAssignment.freeCoordEquiv (κ (M N)))
  let mapSym : Option (Fin (2 * N + 1)) → Option (Fin (2 * M N + 1)) :=
    Option.map fun j ↦ (eFree j).val
  let fallback : Fin (2 * N + 1) := ⟨0, by omega⟩
  let pr : PseudoReduction (lonelyProblem.inst N) ((lonelyProblem.restrict κ).inst (M N)) :=
    { f := fun j ↦ QueryTree.queryCoord (eCoord j) mapSym
      g := fun i' ↦ QueryTree.leaf <|
        if hfree : κ (M N) i' = none then eFree.symm ⟨i', hfree⟩ else fallback }
  have hy_free : ∀ (x : (lonelyProblem.inst N).Input) (i' : Fin (2 * M N + 1))
      (hfree : κ (M N) i' = none),
      PartialAssignment.subst (κ (M N)) (pr.evalF x) i' =
        mapSym (x (eFree.symm ⟨i', hfree⟩)) := by
    intro x i' hfree
    rw [PartialAssignment.subst_of_none (κ (M N)) _ hfree]
    simp only [pr, PseudoReduction.evalF_apply, QueryTree.eval_queryCoord, eFree,
      Equiv.symm_trans_apply, Equiv.symm_symm]
  have hMaps : ∀ x ∈ lonelyHard N,
      PartialAssignment.subst (κ (M N)) (pr.evalF x) ∈ lonelyHard (M N) := by
    intro x hx
    refine ⟨⟨fun i' j' ↦ ?_, fun i' hself ↦ ?_⟩, ?_⟩
    · have hpair : ∀ u v, PartialAssignment.subst (κ (M N)) (pr.evalF x) u = some v →
          PartialAssignment.subst (κ (M N)) (pr.evalF x) v = some u := fun u v huv ↦ by
        cases hu : κ (M N) u with
        | some a =>
          rw [PartialAssignment.subst_of_some _ _ hu] at huv
          cases a with
          | none => exact False.elim (hκp.1 u hu)
          | some w =>
            have hw : w = v := Option.some.inj huv
            subst hw
            rw [PartialAssignment.subst_of_some _ _ ((hκp.2.2 u w).mp hu)]
        | none =>
          rw [hy_free x u hu] at huv
          cases hxu : x (eFree.symm ⟨u, hu⟩) with
          | none => simp [mapSym, hxu] at huv
          | some k =>
            simp only [mapSym, hxu, Option.map_some, Option.some.injEq] at huv
            subst huv
            rw [hy_free x (eFree k).val (eFree k).property, Equiv.symm_apply_apply,
              (hx.1.1 (eFree.symm ⟨u, hu⟩) k).mp hxu]
            simp only [mapSym, Option.map_some, Option.some.injEq]
            exact congrArg Subtype.val (eFree.apply_symm_apply ⟨u, hu⟩)
      exact ⟨hpair i' j', hpair j' i'⟩
    · cases hi : κ (M N) i' with
      | some a =>
        rw [PartialAssignment.subst_of_some _ _ hi] at hself
        exact hκp.2.1 i' (hself ▸ hi)
      | none =>
        rw [hy_free x i' hi] at hself
        cases hxi : x (eFree.symm ⟨i', hi⟩) with
        | none => simp [mapSym, hxi] at hself
        | some k =>
          simp only [mapSym, hxi, Option.map_some, Option.some.injEq] at hself
          have hk : k = eFree.symm ⟨i', hi⟩ :=
            eFree.injective (Subtype.ext (hself.trans
              (congrArg Subtype.val (eFree.apply_symm_apply ⟨i', hi⟩)).symm))
          exact hx.1.2 (eFree.symm ⟨i', hi⟩) (hk ▸ hxi)
    · obtain ⟨i₀, hi₀, huniq⟩ := hx.2
      refine ⟨(eFree i₀).val, ?_, fun j' hj' ↦ ?_⟩
      · dsimp only
        rw [hy_free x (eFree i₀).val (eFree i₀).property, Equiv.symm_apply_apply, hi₀]; rfl
      · dsimp only at hj'
        cases hj : κ (M N) j' with
        | some a =>
          rw [PartialAssignment.subst_of_some _ _ hj] at hj'
          exact False.elim (hκp.1 j' (hj' ▸ hj))
        | none =>
          rw [hy_free x j' hj] at hj'
          have hxj : x (eFree.symm ⟨j', hj⟩) = none := by
            cases hval : x (eFree.symm ⟨j', hj⟩)
            · rfl
            · simp [mapSym, hval] at hj'
          have hEq := huniq (eFree.symm ⟨j', hj⟩) hxj
          have hsub : ⟨j', hj⟩ = eFree i₀ := by
            rw [← hEq, Equiv.apply_symm_apply]
          exact congrArg Subtype.val hsub
  refine ⟨pr, hMaps, ?_, ?_⟩
  · intro x hx i' ho
    have hyHard : PartialAssignment.subst (κ (M N)) (pr.evalF x) ∈ lonelyHard (M N) := hMaps x hx
    change (lonelyInst (M N)).rel (PartialAssignment.subst (κ (M N)) (pr.evalF x)) i' at ho
    have hy_none : PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = none := by
      cases hyi : PartialAssignment.subst (κ (M N)) (pr.evalF x) i' with
      | none => rfl
      | some j' =>
        exfalso
        rw [lonelyInst_rel_some hyi] at ho
        rcases ho with h1 | hne
        · exact hyHard.1.2 i' (h1 ▸ hyi)
        · exact hne ((hyHard.1.1 i' j').mp hyi)
    cases hfree : κ (M N) i' with
    | some a =>
      rw [PartialAssignment.subst_of_some _ _ hfree] at hy_none
      exact False.elim (hκp.1 i' (hy_none ▸ hfree))
    | none =>
      rw [hy_free x i' hfree] at hy_none
      have hxnone : x (eFree.symm ⟨i', hfree⟩) = none := by
        cases hval : x (eFree.symm ⟨i', hfree⟩)
        · rfl
        · simp [mapSym, hval] at hy_none
      simp only [pr, PseudoReduction.evalG_apply, QueryTree.eval_leaf, hfree, ↓reduceDIte]
      simp [hxnone]
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨le_trans ?_ (le_max_left 1 _), le_max_right _ _⟩
    rw [PseudoReduction.depth_le_iff]
    exact ⟨fun j ↦ QueryTree.depth_queryCoord_le _ _, fun _ ↦ by simp [pr]⟩

/-! ### Headline Theorem for `PPA` (`Lonely`) -/

/-- Main `PPA` theorem (Section 4.4, `arxiv_1.tex:769-846`): for any `S ∈ TFNP`, if `Lonely` is
not deterministically reducible to `S`, then `Lonely` is not randomized-reducible to `S`. -/
theorem lonely_no_randReducible_of_no_reducible {S : SearchProblem} (hS : S.InTFNP)
    (hNoRed : ¬ Reducible lonelyProblem S) :
    ¬ RandReducible lonelyProblem S := by
  classical
  have hNoCons : ¬ ReducibleFrom lonelyProblem lonelyConsistent S := fun h ↦
    hNoRed (reducibleOn_trans lonely_reducible_consistent h)
  have hNoHard : ¬ ReducibleFrom lonelyProblem lonelyHard S := by
    intro hred
    apply hNoCons
    have hsub : ∀ N, lonelyHard N ⊆ lonelyConsistent N := fun _ _ hx ↦ hx.1
    refine (reducibleFrom_iff_of_dense_subset lonelyProblem_inTFNP hS hsub fun _ _ ↦ ?_).mp hred
    exact ⟨0, fun _ _ _ hnw _ hext ↦ lonely_dense_extends hnw hext⟩
  have hNoRandHard : ¬ RandReducibleFrom lonelyProblem lonelyHard S := by
    refine no_randReducible_of_no_reducible lonelyProblem_inTFNP hS hNoHard fun p hp ↦ ?_
    let r : ℕ → ℕ := fun N ↦ max (p N) 1
    have hr : IsPolyLog r := hp.max (isPolyLog_const 1)
    let s : ℕ → ℕ := fun N ↦ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
    let η : ℕ → ℝ := fun N ↦
      ((3 * (r N : ℝ)) * (s N : ℝ) ^ 2) / ((N - s N - r N + 1 : ℕ) : ℝ)
    have hη_lim : Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ ((1 : ℝ) / 5)) atTop (nhds 0) := by
      have h0 := (pigeon_ratio_tendsto_zero hr).const_mul (3 : ℝ)
      rw [mul_zero] at h0
      exact h0.congr fun N ↦ by simp only [η]; ring
    have hr_div :
        Tendsto (fun N : ℕ ↦ ((r N : ℝ) + 2) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have h1 := hr.div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 := (isPolyLog_const 2).div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      simpa [add_div] using h1.add h2
    have hη_lt1 : ∀ᶠ N : ℕ in atTop, η N < 1 := by
      have hev := hη_lim.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [eventually_ge_atTop 1, hev] with N hN hlt
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      have hη_nn : 0 ≤ η N := by positivity
      nlinarith
    have hev_all : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧ r N + 1 ≤ s N ∧ s N + r N ≤ N ∧ η N < 1 := by
      have hsmall := hr_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hsmall_s := hinv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [eventually_ge_atTop 16, hsmall, hsmall_s, hη_lt1] with N hN hrlt hslt hηlt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hr2 : (r N : ℝ) + 2 < (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        (div_lt_iff₀ hpow_pos).mp hrlt
      have hs_gt : (N : ℝ) ^ ((1 : ℝ) / 4) - 1 < (s N : ℝ) := Nat.sub_one_lt_floor _
      have hrs : r N + 1 ≤ s N := by
        have hltR : (r N : ℝ) + 1 < (s N : ℝ) := by
          have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            calc
              (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
                rw [← h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
          linarith
        exact_mod_cast hltR.le
      have hsr : s N + r N ≤ N := by
        have hs_le : (s N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
        have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 4 := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_neg hNpos.le, ← one_div]
            have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
            field_simp [hNpos.ne', h34]
            linarith
          have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [h1]
          have := (div_lt_iff₀ hNpos).mp hlt
          linarith
        have hR : (s N : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast hR
      exact ⟨hN, hrs, hsr, hηlt⟩
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨N₀, hN₀⟩ := hev_all
    have hN₀ge : 2 ≤ N₀ := by have := (hN₀ N₀ le_rfl).1; omega
    let P₁ : ∀ N, Finset (lonelyProblem.inst N).PA := fun N ↦ lonelyP N (r N)
    let P₂ : ∀ N, Finset (lonelyProblem.inst N).PA := fun N ↦ lonelyP N (N - s N)
    refine ⟨N₀, P₁, P₂, ?_, ?_, ?_, (1 : ℝ) / 5, η, by norm_num, hη_lim, ?_⟩
    · intro N hN ρ hnw hsz _
      obtain ⟨_, hrs, hsr, _⟩ := hN₀ N hN
      refine ⟨cfilter (P₁ N) fun τ ↦ PartialAssignment.ExtendsPA τ ρ, cfilter_subset _ _,
        fun x hx ↦ ?_⟩
      constructor
      · intro hext
        obtain ⟨τ, hτ, hτρ, hxτ⟩ := lonely_exists_refine (r := r N) hx hnw
          (hsz.trans (le_max_left (p N) 1)) (by omega) hext
        exact ⟨τ, mem_cfilter.mpr ⟨hτ, hτρ⟩, hxτ⟩
      · rintro ⟨τ, hτ, hxτ⟩
        exact PartialAssignment.extends_of_extendsPA hxτ (mem_cfilter.mp hτ).2
    · intro κ hκ
      exact lonely_reducible_restrict hN₀ge hκ
    · intro N hN
      obtain ⟨_, _, _, _⟩ := hN₀ N hN
      exact lonely_uniformExtension (by omega)
    · intro N hN T hT
      obtain ⟨_, hrs, hsr, hηlt⟩ := hN₀ N hN
      have hr1 : 1 ≤ r N := le_max_right (p N) 1
      have hbound := lonely_tiling_bound (N := N) (r := r N) (s := s N)
        hr1 hrs hsr (by simpa [η] using hηlt) hT
      simpa [η, P₂] using hbound
  intro hRand
  exact hNoRandHard (randReducibleOn_of_subset (fun _ _ _ ↦ Set.mem_univ _) hRand)

/-- Equivalence of deterministic and randomized reducibility from `Lonely` to any `S ∈ TFNP`. -/
theorem lonely_reducible_iff_randReducible {S : SearchProblem} (hS : S.InTFNP) :
    Reducible lonelyProblem S ↔ RandReducible lonelyProblem S :=
  ⟨randReducibleOn_of_reducibleOn, fun h ↦ by
    by_contra hno
    exact lonely_no_randReducible_of_no_reducible hS hno h⟩

end Papers.arxiv_2606_04697
