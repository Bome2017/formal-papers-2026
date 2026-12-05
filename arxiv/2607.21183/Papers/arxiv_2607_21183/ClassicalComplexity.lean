module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.ClassicalEPEN
public import Papers.arxiv_2607_21183.ABDSigmaP2Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Polymorphism
import Mathlib.Data.List.GetD

/-!
# Classical Complexity Classifications of `RepABD(Γ)` and `RepABDsub(Γ)` (Section 4)

- **Lemma 4.7 (`lemma_RepABDsub_coNP_hard`)**: `R_= ∈ ⟨Γ⟩_≠ → RepABDsub(Γ)` is `coNP`-hard.
- **Theorem 4.5 (`theorem_RepABD_classification`)**: complete 5-way classification of `RepABD(Γ)`.
- **Theorem 4.9 (`theorem_RepABDsub_classification`)**: complete 5-way classification of
  `RepABDsub(Γ)`.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma 4.7 (`lem:RepABDsub-coNP-hard`): `R_= ∈ ⟨Γ⟩_≠ → RepABDsub(Γ)` is `coNP`-hard -/

/-- **Lemma 4.7** of `arXiv:2607.21183`:
if `R_= ∈ ⟨Γ⟩_≠`, then `RepABDsub(Γ)` is `coNP`-hard. -/
theorem lemma_RepABDsub_coNP_hard {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : eqRel ∈ closNeq (langOf arity sem)) :
    coNPHard (encRepABDInstance encRel) (RepABDsub arity sem) := by
  classical
  let eqAr : Unit → ℕ := fun _ => 2
  let eqSem : Unit → List Bool → Bool := fun _ bs => match bs with | [a, b] => a == b | _ => false
  let encU : Unit ↪ List Bool :=
    Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
  have hsubU : langOf eqAr eqSem ⊆ closNeq (langOf arity sem) := by
    rintro _ ⟨⟨⟩, rfl⟩
    convert h using 1; ext; · rfl
    · refine heq_of_eq (Set.ext fun a => ?_)
      change (eqSem () (List.ofFn a) = true) ↔ a 0 = a 1
      simp [eqSem]
  obtain ⟨g, hg_poly, _, hg_sub, _, _, _, _⟩ :=
    lemma_baseIndneq encU encRel eqAr eqSem arity sem hsubU
  -- For each `i < n`, add `(3*i = 3*i + 1)` and `(3*i + 1 = 3*i + 2)` to `KB`, `3*i, 3*i+1` to `H`,
  -- and `3*i + 2` to `M`; minimal explanations select exactly one of `{3*i, 3*i+1}` per `i`,
  -- doubling Hamming distance (`k = 2 * radius`)!
  let r0 : CoveringRadiusInstance → RepABDInstance Unit := fun x =>
    if x.code.all (fun c => decide (c.length = x.len)) then
      if x.radius = 0 then
        if coveringRadiusZeroCheck x then repNoInstance Unit else repYesInstance Unit
      else
        ⟨(List.range x.len).flatMap fun i =>
            [⟨(), [3 * i, 3 * i + 1]⟩, ⟨(), [3 * i + 1, 3 * i + 2]⟩],
         (List.range x.len).flatMap fun i => [3 * i, 3 * i + 1],
         (List.range x.len).map fun i => 3 * i + 2,
         x.code.map fun c => (List.range x.len).map fun i =>
           if c.getD i false then 3 * i else 3 * i + 1,
         2 * x.radius⟩
    else repYesInstance Unit
  have hr0_poly : ComputableInPolyTime r0 encCoveringRadius (encRepABDInstance encU) := by
    have hcode := encCoveringRadius_code_polyTime (.id' (encIn := encCoveringRadius))
    have hlen := encCoveringRadius_len_polyTime (.id' (encIn := encCoveringRadius))
    have hrad := encCoveringRadius_radius_polyTime (.id' (encIn := encCoveringRadius))
    have hwf : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => x.code.all (fun c => decide (c.length = x.len)))
        encCoveringRadius encBool := by
      refine allWithInput (test := fun x c => decide (c.length = x.len)) hcode ?_
      have hcl : ComputableInPolyTime (fun q : CoveringRadiusInstance × List Bool => q.2.length)
          (encPair encCoveringRadius encBits) encUnary := by fun_prop
      exact decide_eq' hcl (hlen.comp (fst _ _))
    have hr0_chk : ComputableInPolyTime (fun x : CoveringRadiusInstance => decide (x.radius = 0))
        encCoveringRadius encBool := decide_eq' hrad (const 0)
    have hkb : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => (List.range x.len).flatMap fun i =>
          [(⟨(), [3 * i, 3 * i + 1]⟩ : Constraint Unit ℕ), ⟨(), [3 * i + 1, 3 * i + 2]⟩])
        encCoveringRadius (encCSP encU encNat) := by
      refine flatMapWithInput (range.comp hlen) ?_
      have hi := unary_to_binary.comp (snd encCoveringRadius encUnary)
      have hc1 : ComputableInPolyTime
          (fun p : CoveringRadiusInstance × ℕ => (⟨(), [3 * p.2, 3 * p.2 + 1]⟩ : Constraint Unit ℕ))
          (encPair encCoveringRadius encUnary) (encConstraint encU encNat) :=
        encConstraint_mk_polyTime (const ())
          (cons' (binary_mul' (const 3) hi)
            (cons' (binary_add' (binary_mul' (const 3) hi) (const 1)) (const [])))
      have hc2 : ComputableInPolyTime
          (fun p : CoveringRadiusInstance × ℕ =>
            (⟨(), [3 * p.2 + 1, 3 * p.2 + 2]⟩ : Constraint Unit ℕ))
          (encPair encCoveringRadius encUnary) (encConstraint encU encNat) :=
        encConstraint_mk_polyTime (const ())
          (cons' (binary_add' (binary_mul' (const 3) hi) (const 1))
            (cons' (binary_add' (binary_mul' (const 3) hi) (const 2)) (const [])))
      exact cons' hc1 (cons' hc2 (const []))
    have hH : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => (List.range x.len).flatMap fun i => [3 * i, 3 * i + 1])
        encCoveringRadius (encList encNat) := by
      refine flatMapWithInput (range.comp hlen) ?_
      have hi := unary_to_binary.comp (snd encCoveringRadius encUnary)
      exact cons' (binary_mul' (const 3) hi)
        (cons' (binary_add' (binary_mul' (const 3) hi) (const 1)) (const []))
    have hM : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => (List.range x.len).map fun i => 3 * i + 2)
        encCoveringRadius (encList encNat) :=
      mapWithInput (f := fun _ i => 3 * i + 2) (range.comp hlen)
        (binary_add' (binary_mul' (const 3) (unary_to_binary.comp (snd _ _))) (const 2))
    have hS : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => x.code.map fun c => (List.range x.len).map fun i =>
          if c.getD i false then 3 * i else 3 * i + 1)
        encCoveringRadius (encList (encList encNat)) := by
      refine mapWithInput hcode ?_
      refine mapWithInput (range.comp (hlen.comp (fst _ _))) ?_
      have hi := unary_to_binary.comp (snd (encPair encCoveringRadius encBits) encUnary)
      exact (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false).ite
        (binary_mul' (const 3) hi)
        (binary_add' (binary_mul' (const 3) hi) (const 1))
    have hk := binary_mul' (const 2) hrad
    have hall := hwf.ite
      (hr0_chk.ite
        (computableInPolyTime_coveringRadiusZeroCheck.ite
          (const (repNoInstance Unit)) (const (repYesInstance Unit)))
        (encRepABDInstance_mk_polyTime encU hkb hH hM hS hk))
      (const (repYesInstance Unit))
    convert hall using 1
    funext x; simp only [r0, decide_eq_true_eq]
  have hr0_iff : ∀ x, x ∈ CoveringRadiusᶜ ↔ r0 x ∈ RepABDsub eqAr eqSem := by
    intro x
    by_cases hWF : x.WellFormed
    · have hwf_t : (x.code.all fun c => decide (c.length = x.len)) = true :=
        List.all_eq_true.mpr fun c hc => decide_eq_true (hWF c hc)
      by_cases hr0 : x.radius = 0
      · simp only [r0, hwf_t, ↓reduceIte, hr0]
        rw [Set.mem_compl_iff, ← coveringRadiusZeroCheck_iff x hWF hr0]
        cases hchk : coveringRadiusZeroCheck x
        · simp [repYesInstance_mem_RepABDsub]
        · simp [repNoInstance_not_mem_RepABDsub]
      · simp only [r0, hwf_t, ↓reduceIte, hr0]
        set I : RepABDInstance Unit :=
          ⟨(List.range x.len).flatMap fun i =>
              [⟨(), [3 * i, 3 * i + 1]⟩, ⟨(), [3 * i + 1, 3 * i + 2]⟩],
           (List.range x.len).flatMap fun i => [3 * i, 3 * i + 1],
           (List.range x.len).map fun i => 3 * i + 2,
           x.code.map fun c => (List.range x.len).map fun i =>
             if c.getD i false then 3 * i else 3 * i + 1,
           2 * x.radius⟩
        have hI_WF : I.WellFormed eqAr := by
          refine ⟨⟨fun c hc => ?_, fun u hu => ?_, fun u hu => ?_⟩,
            show 1 ≤ 2 * x.radius by omega, fun E' hE' => ?_⟩
          · obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> rfl
          · obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hu
            refine List.mem_flatMap.mpr ⟨⟨(), [3 * i, 3 * i + 1]⟩,
              List.mem_flatMap.mpr ⟨i, hi, by simp⟩, hmem⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            exact List.mem_flatMap.mpr ⟨⟨(), [3 * i + 1, 3 * i + 2]⟩,
              List.mem_flatMap.mpr ⟨i, hi, by simp⟩, by simp⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hE'
            intro u hu; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
            split_ifs <;> simp
        -- Characterize `IsExplanation` and `IsMinExplanation` of `I.toAbduction`:
        have hexpl_iff : ∀ E : Finset ℕ, IsExplanation eqSem I.toAbduction E ↔
            E ⊆ I.H.toFinset ∧ ∀ i < x.len, 3 * i ∈ E ∨ 3 * i + 1 ∈ E := by
          intro E
          constructor
          · rintro ⟨hsub, _, hent⟩
            refine ⟨hsub, fun i hi => ?_⟩
            by_contra hnone
            push Not at hnone
            let τ : ℕ → Bool := fun u => !(decide (u / 3 = i))
            have hτkb : I.kb.eval eqSem τ = true := by
              rw [CSP.eval, List.all_eq_true]; intro c hc
              obtain ⟨j, _, hmem⟩ := List.mem_flatMap.mp hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;>
                simp [Constraint.eval, eqSem, τ, show (3 * j) / 3 = j by omega,
                  show (3 * j + 1) / 3 = j by omega, show (3 * j + 2) / 3 = j by omega]
            have hτE : ∀ u ∈ E, τ u = true := fun u hu => by
              have := hsub hu; rw [List.mem_toFinset] at this
              obtain ⟨j, _, hmem⟩ := List.mem_flatMap.mp this
              have hjne : j ≠ i := by
                rintro rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl
                · exact hnone.1 hu
                · exact hnone.2 hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;>
                simp [τ, show (3 * j) / 3 = j by omega, show (3 * j + 1) / 3 = j by omega, hjne]
            have := hent τ hτkb hτE (3 * i + 2) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
            simp [τ, show (3 * i + 2) / 3 = i by omega] at this
          · rintro ⟨hsub, hcov⟩
            refine ⟨hsub, ⟨fun _ => true, by
              rw [CSP.eval, List.all_eq_true]; intro c hc
              obtain ⟨j, _, hmem⟩ := List.mem_flatMap.mp hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> rfl, fun _ _ => rfl⟩,
              fun τ hτkb hτE m hm => ?_⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
            have he1 := (List.all_eq_true.mp hτkb) ⟨(), [3 * i, 3 * i + 1]⟩
              (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)
            have he2 := (List.all_eq_true.mp hτkb) ⟨(), [3 * i + 1, 3 * i + 2]⟩
              (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)
            simp only [Constraint.eval, List.map_cons, List.map_nil, eqSem, beq_iff_eq] at he1 he2
            rcases hcov i (List.mem_range.mp hi) with h1 | h2
            · rw [← he2, ← he1]; exact hτE _ h1
            · rw [← he2]; exact hτE _ h2
        let encVec (v : List Bool) : Finset ℕ :=
          ((List.range x.len).map fun i => if v.getD i false then 3 * i else 3 * i + 1).toFinset
        have hmin_iff : ∀ E : Finset ℕ, IsMinExplanation eqSem I.toAbduction E ↔
            ∃ v : List Bool, v.length = x.len ∧ E = encVec v := by
          intro E
          constructor
          · rintro ⟨hE, hmin⟩
            obtain ⟨hsub, hcov⟩ := (hexpl_iff E).mp hE
            let v : List Bool := (List.range x.len).map fun i => decide (3 * i ∈ E)
            refine ⟨v, by simp [v], ?_⟩
            have hsub_v : encVec v ⊆ E := fun u hu => by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
              have hilt := List.mem_range.mp hi
              rw [List.getD_eq_getElem v _ (by simp [v, hilt])]
              simp only [v, List.getElem_map, List.getElem_range]
              split_ifs with h3
              · exact of_decide_eq_true h3
              · rw [decide_eq_true_eq] at h3
                exact (hcov i hilt).resolve_left h3
            have hE_v : IsExplanation eqSem I.toAbduction (encVec v) := (hexpl_iff _).mpr ⟨
              fun u hu => by
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
                rw [List.mem_toFinset]; refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
                split_ifs <;> simp,
              fun i hi => by
                cases hv : v.getD i false
                · right
                  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
                  rw [hv]; rfl
                · left
                  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
                  rw [hv]; rfl⟩
            by_contra hne
            exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_v, fun h => hne h.symm⟩) hE_v
          · rintro ⟨v, hvlen, rfl⟩
            refine ⟨(hexpl_iff _).mpr ⟨fun u hu => by
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
                rw [List.mem_toFinset]; refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
                split_ifs <;> simp,
              fun i hi => by
                cases hv : v.getD i false
                · right
                  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
                  rw [hv]; rfl
                · left
                  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
                  rw [hv]; rfl⟩,
              fun E' hss hE' => ?_⟩
            obtain ⟨_, hcov'⟩ := (hexpl_iff E').mp hE'
            obtain ⟨u, huV, huE'⟩ : ∃ u ∈ encVec v, u ∉ E' := by
              by_contra hall; push Not at hall
              exact (Finset.ssubset_iff_subset_ne.mp hss).2
                (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hss).1 hall)
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp huV)
            have hilt := List.mem_range.mp hi
            split_ifs at huE' with hvi
            · have h31 : 3 * i + 1 ∈ E' := (hcov' i hilt).resolve_left huE'
              have h31v := (Finset.ssubset_iff_subset_ne.mp hss).1 h31
              obtain ⟨j, _, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h31v)
              split_ifs at heq with hvj
              · omega
              · have hji : j = i := by omega
                subst hji; rw [hvi] at hvj; exact absurd hvj (by decide)
            · have h30 : 3 * i ∈ E' := (hcov' i hilt).resolve_right huE'
              have h30v := (Finset.ssubset_iff_subset_ne.mp hss).1 h30
              obtain ⟨j, _, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h30v)
              split_ifs at heq with hvj
              · have hji : j = i := by omega
                subst hji; exact hvi hvj
              · omega
        -- Key distance lemma: `symmDiffCard (encVec v) (encVec c) = 2 * hammingDist v c`!
        have hdist : ∀ v c : List Bool, v.length = x.len →
            symmDiffCard (encVec v) (encVec c) = 2 * hammingDist v c := by
          intro v c hvlen
          have hset : symmDiff (encVec v) (encVec c) =
              (((List.range x.len).filter fun i => v.getD i false != c.getD i false).flatMap
                fun i => [3 * i, 3 * i + 1]).toFinset := by
            ext u
            simp only [Finset.mem_symmDiff, encVec, List.mem_toFinset, List.mem_flatMap,
              List.mem_filter, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil,
              or_false]
            constructor
            · rintro (⟨⟨i, hi, rfl⟩, hnot⟩ | ⟨⟨i, hi, rfl⟩, hnot⟩)
              · refine ⟨i, ⟨hi, ?_⟩, ?_⟩
                · cases hv : v.getD i false <;> cases hc : c.getD i false
                  · exfalso; exact hnot ⟨i, hi, by rw [hv, hc]⟩
                  · simp
                  · simp
                  · exfalso; exact hnot ⟨i, hi, by rw [hv, hc]⟩
                · split_ifs <;> simp
              · refine ⟨i, ⟨hi, ?_⟩, ?_⟩
                · cases hv : v.getD i false <;> cases hc : c.getD i false
                  · exfalso; exact hnot ⟨i, hi, by rw [hv, hc]⟩
                  · simp
                  · simp
                  · exfalso; exact hnot ⟨i, hi, by rw [hv, hc]⟩
                · split_ifs <;> simp
            · rintro ⟨i, ⟨hi, hne⟩, rfl | rfl⟩
              · cases hv : v.getD i false <;> cases hc : c.getD i false
                · rw [hv, hc] at hne; exact absurd hne (by decide)
                · right; refine ⟨⟨i, hi, by rw [hc]; rfl⟩, ?_⟩
                  rintro ⟨j, _, he⟩
                  split_ifs at he with hvj
                  · have hji : j = i := by omega
                    subst hji; rw [hv] at hvj; exact absurd hvj (by decide)
                  · omega
                · left; refine ⟨⟨i, hi, by rw [hv]; rfl⟩, ?_⟩
                  rintro ⟨j, _, he⟩
                  split_ifs at he with hcj
                  · have hji : j = i := by omega
                    subst hji; rw [hc] at hcj; exact absurd hcj (by decide)
                  · omega
                · rw [hv, hc] at hne; exact absurd hne (by decide)
              · cases hv : v.getD i false <;> cases hc : c.getD i false
                · rw [hv, hc] at hne; exact absurd hne (by decide)
                · left; refine ⟨⟨i, hi, by rw [hv]; rfl⟩, ?_⟩
                  rintro ⟨j, _, he⟩
                  split_ifs at he with hcj
                  · omega
                  · have hji : j = i := by omega
                    subst hji; rw [hc] at hcj; exact absurd hcj (by decide)
                · right; refine ⟨⟨i, hi, by rw [hc]; rfl⟩, ?_⟩
                  rintro ⟨j, _, he⟩
                  split_ifs at he with hvj
                  · omega
                  · have hji : j = i := by omega
                    subst hji; rw [hv] at hvj; exact absurd hvj (by decide)
                · rw [hv, hc] at hne; exact absurd hne (by decide)
          have hnd : (((List.range x.len).filter fun i => v.getD i false != c.getD i false).flatMap
              fun i => [3 * i, 3 * i + 1]).Nodup := by
            rw [List.nodup_flatMap]
            refine ⟨fun i _ => by simp,
              List.Pairwise.imp (fun {i j} hij => fun u hu1 hu2 => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
                rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> omega)
                (List.nodup_range.filter _)⟩
          rw [symmDiffCard_eq, hset, List.toFinset_card_of_nodup hnd, List.length_flatMap]
          have hlen_f : ∀ l : List ℕ, (l.map fun _ => 2).sum = 2 * l.length := by
            intro l; induction l with
            | nil => simp
            | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
          have := hlen_f ((List.range x.len).filter fun i => v.getD i false != c.getD i false)
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
          rw [this, ← List.countP_eq_length_filter, hammingDist_eq, hvlen]
        have hS_ok : ∀ E' ∈ I.S, IsMinExplanation eqSem I.toAbduction E'.toFinset :=
          fun E' hE' => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hE'
          exact (hmin_iff _).mpr ⟨c, hWF c hc, rfl⟩
        simp only [Set.mem_compl_iff, mem_CoveringRadius_iff, hWF,
          not_exists, not_and, not_forall, not_lt, mem_RepABDsub_iff, hI_WF, true_and]
        constructor
        · intro hcov
          refine ⟨hS_ok, fun E hminE => ?_⟩
          obtain ⟨v, hvlen, rfl⟩ := (hmin_iff E).mp hminE
          obtain ⟨c, hc, hd⟩ := hcov v hvlen
          refine ⟨(List.range x.len).map fun i => if c.getD i false then 3 * i else 3 * i + 1,
            List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
          change symmDiffCard (encVec v) (encVec c) ≤ 2 * x.radius
          rw [hdist v c hvlen]; omega
        · rintro ⟨_, hrep⟩ v hvlen
          obtain ⟨E', hE', hd⟩ := hrep (encVec v) ((hmin_iff _).mpr ⟨v, hvlen, rfl⟩)
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hE'
          refine ⟨c, hc, ?_⟩
          have hd' : symmDiffCard (encVec v) (encVec c) ≤ 2 * x.radius := hd
          rw [hdist v c hvlen] at hd'; omega
    · have hwf_f : (x.code.all fun c => decide (c.length = x.len)) = false := by
        rw [List.all_eq_false]; rw [CoveringRadiusInstance.wellFormed_iff] at hWF
        push Not at hWF; obtain ⟨c, hc, hne⟩ := hWF
        exact ⟨c, hc, by simp [hne]⟩
      simp only [r0, hwf_f, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
        mem_CoveringRadius_iff]
      exact ⟨fun _ => repYesInstance_mem_RepABDsub eqAr eqSem, fun _ h => hWF h.1⟩
  exact CoveringRadius.npHard.compl.trans
    ⟨fun x => g (r0 x), hg_poly.comp hr0_poly, fun x => (hr0_iff x).trans (hg_sub (r0 x))⟩

/-! ### Theorem 4.5 & Theorem 4.9: Full Classical Complexity Classifications -/

/-- `SigmaPHard k` transfers to `PiPHard k` on the complement. -/
private theorem sigmaPHard_compl {β : Type} {k : ℕ} {encB : β ↪ List Bool} {B : Set β}
    (h : SigmaPHard k encB B) : PiPHard k encB Bᶜ :=
  fun {_} enc A hA => by
    have hAc : Aᶜ ∈ SigmaP k enc := compl_mem_PiP_iff.mp (by simpa using hA)
    simpa using (h enc Aᶜ hAc).compl

/-- Constant-false unary polymorphism `fun _ => false` preserves `falseRel`. -/
private theorem constFalse_preserves_coClone_IR0 {R : BooleanRelation}
    (hR : R ∈ coClone_IR0) (a : Fin R.arity → Bool) (ha : a ∈ R.rel) :
    (fun _ => false) ∈ R.rel := by
  let constFalseOp : (Fin 1 → Bool) → Bool := fun _ => false
  have hpres : constFalseOp ∈ (polClone {falseRel}).operations 1 := by
    refine ⟨Nat.zero_lt_one, fun f hf _ _ => ?_⟩
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact rfl
  have hfp := mem_clos_iff_polymorphisms.mp hR 1 constFalseOp hpres
  simpa [constFalseOp] using hfp (fun _ => a) (fun _ => ha)

/-- **Theorem 4.5** of `arXiv:2607.21183`: complete 5-way classical complexity classification of
`RepABD(Γ)`. -/
theorem theorem_RepABD_classification {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let Γ := langOf arity sem
    ((coClone_IN2 ⊆ clos Γ ∨ coClone_II0 ⊆ clos Γ) →
      PiPComplete 2 (encRepABDInstance encRel) (RepABD arity sem)) ∧
    (coClone_IN ⊆ clos Γ →
      coNPHard (encRepABDInstance encRel) (RepABD arity sem) ∧
      NPHard (encRepABDInstance encRel) (RepABD arity sem)) ∧
    ((coClone_IS1_2 ⊆ clos Γ ∨ coClone_IM ⊆ clos Γ ∨ coClone_IR1 ⊆ clos Γ ∨
        coClone_ID ⊆ clos Γ ∨ coClone_IL ⊆ clos Γ) →
      IsSchaefer Γ →
      coNPComplete (encRepABDInstance encRel) (RepABD arity sem)) ∧
    (clos Γ ⊆ coClone_IR0 → trivialRel ∈ closNeq Γ →
      coNPComplete (encRepABDInstance encRel) (RepABD arity sem)) ∧
    (clos Γ ⊆ coClone_IR0 → trivialRel ∉ closNeq Γ →
      RepABD arity sem ∈ P (encRepABDInstance encRel)) := by
  intro Γ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hco
    refine ⟨(lemma_PiP2_membership encRel arity sem).1, ?_⟩
    exact (sigmaPHard_compl (ABD_sigmaP2Hard_of_IN2_or_II0 encRel arity sem hco)).trans
      (lemma_ABD_to_RepABD encRel arity sem)
  · intro hIN
    have hcoNP := lemma_P1ABDcoNPhard encRel arity sem
      (Or.inl (by
        obtain ⟨R, hR, h2⟩ := exists_two_tuples_of_coClone (Or.inr (Or.inl hIN))
        exact (lemma_weak_def Γ).2.2.1 ⟨R, hR, h2⟩ ▸ subset_closNeq _ (Or.inr rfl)))
    have hNP := (ABD_coNPHard_and_paraCoNPHard_of_IN encRel arity sem hIN).1.compl.trans
      (lemma_ABD_to_RepABD encRel arity sem)
    exact ⟨hcoNP, hNP⟩
  · intro hC hS
    have hmem := (lemma_sat_to_rep encRel arity sem
      (mem_P_CSPSAT_plus_of_isSchaefer encRel arity sem hS)).1
    have hhard := lemma_P1ABDcoNPhard encRel arity sem (trivial_or_true_of_coClone_lower hC)
    exact ⟨hmem, hhard⟩
  · intro hIR0 htriv
    have hS : IsSchaefer Γ := Or.inl ((subset_clos Γ).trans (hIR0.trans (by
      rw [coClone_IR0_eq, coClone_IE2_eq]
      exact clos_mono (Set.singleton_subset_iff.mpr (Or.inl (Or.inl rfl))))))
    exact ⟨(lemma_sat_to_rep encRel arity sem
        (mem_P_CSPSAT_plus_of_isSchaefer encRel arity sem hS)).1,
      lemma_P1ABDcoNPhard encRel arity sem (Or.inl htriv)⟩
  · -- Part 5: every `r : Rel` is either empty or `{fun _ => false}`, so `E = ∅` is the only
    -- possible explanation!
    intro hIR0 hnottriv
    classical
    have hchar : ∀ r : Rel,
        (∀ a : Fin (arity r) → Bool, a ∉ CSP.booleanRelation arity sem r) ∨
        (∀ a : Fin (arity r) → Bool, a ∈ CSP.booleanRelation arity sem r ↔ a = fun _ => false) := by
      intro r
      let R : BooleanRelation := ⟨arity r, CSP.booleanRelation arity sem r⟩
      have hR_mem : R ∈ Γ := ⟨r, rfl⟩
      have hR_IR0 : R ∈ coClone_IR0 := hIR0 (subset_clos Γ hR_mem)
      by_cases hne : ∃ a, a ∈ R.rel
      · right; obtain ⟨a₀, ha₀⟩ := hne
        have hzero : (fun _ => false) ∈ R.rel := constFalse_preserves_coClone_IR0 hR_IR0 a₀ ha₀
        intro a; constructor
        · intro ha
          by_contra hne0
          have htwo : HasAtLeastTwoTuples R := ⟨fun _ => false, a, hzero, ha, fun h => hne0 h.symm⟩
          exact hnottriv ((lemma_weak_def Γ).2.2.1 ⟨R, hR_mem, htwo⟩ ▸
            subset_closNeq _ (Or.inr rfl))
        · rintro rfl; exact hzero
      · left; push Not at hne; exact hne
    obtain ⟨isEmptyRel, hisEmptyRel⟩ : ∃ f : Rel → Bool, ∀ r : Rel,
        f r = decide (∀ a : Fin (arity r) → Bool, a ∉ CSP.booleanRelation arity sem r) :=
      ⟨_, fun _ => rfl⟩
    let dec : RepABDInstance Rel → Bool := fun x =>
      validRepABD arity x &&
        (if !x.kb.any (fun c => isEmptyRel c.rel) && x.M.isEmpty then
          !x.S.isEmpty && x.S.all (·.isEmpty)
         else x.S.isEmpty)
    have hdec_poly : ComputableInPolyTime dec (encRepABDInstance encRel) encBool := by
      have hkb := encRepABDInstance_kb_polyTime encRel
      have hM := encRepABDInstance_M_polyTime encRel
      have hS := encRepABDInstance_S_polyTime encRel
      have hval := computableInPolyTime_validRepABD encRel arity
      have hemp_body : ComputableInPolyTime
          (fun p : RepABDInstance Rel × Constraint Rel ℕ => isEmptyRel p.2.rel)
          (encPair (encRepABDInstance encRel) (encConstraint encRel encNat)) encBool := by
        simpa only [Function.comp_def] using
          (of_finite (encIn := encRel) (encOut := encBool) isEmptyRel).comp
            (encConstraint_rel_polyTime
              (snd (encRepABDInstance encRel) (encConstraint encRel encNat)))
      have hemp : ComputableInPolyTime
          (fun x : RepABDInstance Rel => x.kb.any fun c => isEmptyRel c.rel)
          (encRepABDInstance encRel) encBool :=
        anyWithInput (test := fun _ c => isEmptyRel c.rel) hkb hemp_body
      have hcond := bool_and.comp ((bool_not.comp hemp).prod ((listIsEmpty' encNat).comp hM))
      have hyes := bool_and.comp
        ((bool_not.comp ((listIsEmpty' (encList encNat)).comp hS)).prod
          (allWithInput (test := fun _ E' => E'.isEmpty) hS
            ((listIsEmpty' encNat).comp (snd _ _))))
      exact bool_and.comp (hval.prod (hcond.ite hyes ((listIsEmpty' (encList encNat)).comp hS)))
    refine ⟨dec, hdec_poly, fun x => ?_⟩
    have hrel_eval : ∀ (c : Constraint Rel ℕ) (σ : ℕ → Bool),
        c.scope.length = arity c.rel →
        (isEmptyRel c.rel = true → c.eval sem σ = false) ∧
        (isEmptyRel c.rel = false → (c.eval sem σ = true ↔ ∀ v ∈ c.scope, σ v = false)) := by
      intro c σ hlen
      have hof : c.scope.map σ =
        List.ofFn (fun i : Fin (arity c.rel) => σ (c.scope.getD i.val 0)) := by
        refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
        simp only [List.getElem_map, List.getElem_ofFn]
        rw [List.getD_eq_getElem c.scope _ (by simpa using hj)]
      constructor
      · intro hemp
        rw [hisEmptyRel] at hemp
        have hno : ∀ a, a ∉ CSP.booleanRelation arity sem c.rel := of_decide_eq_true hemp
        rw [Constraint.eval, hof]
        exact Bool.eq_false_iff.mpr (hno _)
      · intro hne
        rw [hisEmptyRel] at hne
        have hne' : ¬∀ a, a ∉ CSP.booleanRelation arity sem c.rel := of_decide_eq_false hne
        have hsing := (hchar c.rel).resolve_left hne'
        rw [Constraint.eval, hof]
        change (fun i : Fin (arity c.rel) => σ (c.scope.getD i.val 0)) ∈
          CSP.booleanRelation arity sem c.rel ↔ _
        rw [hsing, funext_iff]
        constructor
        · intro h v hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          have := h ⟨j, hlen ▸ hj⟩
          rwa [List.getD_eq_getElem c.scope _ hj] at this
        · intro h ⟨j, hj⟩
          rw [List.getD_eq_getElem c.scope _ (hlen.symm ▸ hj)]
          exact h _ (List.getElem_mem _)
    have hexpl_eq : ∀ (hWF : x.WellFormed arity) (E : Finset ℕ),
        IsExplanation sem x.toAbduction E ↔
        ((∀ c ∈ x.kb, isEmptyRel c.rel = false) ∧ x.M = [] ∧ E = ∅) := by
      intro hWF E
      constructor
      · rintro ⟨hEsub, ⟨σ, hσkb, hσE⟩, hent⟩
        have hno_emp : ∀ c ∈ x.kb, isEmptyRel c.rel = false := fun c hc => by
          cases h : isEmptyRel c.rel
          · rfl
          · exfalso; have h1 := (List.all_eq_true.mp hσkb) c hc
            have h2 := (hrel_eval c σ (hWF.1.1 c hc)).1 h
            rw [h1] at h2; exact absurd h2 (by decide)
        have hMnil : x.M = [] := by
          cases hM : x.M with
          | nil => rfl
          | cons m _ =>
            exfalso
            have hm : m ∈ x.M := hM ▸ List.mem_cons_self
            obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp (hWF.1.2.2 m hm)
            have hσm := ((hrel_eval c σ (hWF.1.1 c hc)).2 (hno_emp c hc)).mp
              ((List.all_eq_true.mp hσkb) c hc) m hmc
            have := hent σ hσkb hσE m hm; rw [this] at hσm; exact absurd hσm (by decide)
        have hEnil : E = ∅ := by
          ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
          obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (hWF.1.2.1 v (List.mem_toFinset.mp (hEsub hv)))
          have hσv := ((hrel_eval c σ (hWF.1.1 c hc)).2 (hno_emp c hc)).mp
            ((List.all_eq_true.mp hσkb) c hc) v hvc
          have := hσE v hv; rw [this] at hσv; exact absurd hσv (by decide)
        exact ⟨hno_emp, hMnil, hEnil⟩
      · rintro ⟨hno_emp, hMnil, rfl⟩
        refine ⟨Finset.empty_subset _, ⟨fun _ => false, ?_, fun _ h => nomatch h⟩,
          fun _ _ _ m hm => by change m ∈ x.M at hm; rw [hMnil] at hm; exact nomatch hm⟩
        rw [CSP.eval, List.all_eq_true]; intro c hc
        exact ((hrel_eval c (fun _ => false) (hWF.1.1 c hc)).2 (hno_emp c hc)).mpr fun _ _ => rfl
    simp only [dec, Bool.and_eq_true, validRepABD_eq_true_iff, mem_RepABD_iff]
    refine Iff.symm ?_
    constructor
    · rintro ⟨hWF, hcase⟩
      split_ifs at hcase with hcond
      · have hgood : (∀ c ∈ x.kb, isEmptyRel c.rel = false) ∧ x.M = [] :=
          ⟨by simpa using hcond.1, List.isEmpty_iff.mp hcond.2⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
          List.all_eq_true, List.isEmpty_iff] at hcase
        obtain ⟨⟨E₀, hE₀⟩, hall⟩ := hcase
        refine ⟨hWF, fun E' hE' => (hexpl_eq hWF _).mpr ⟨hgood.1, hgood.2, by simp [hall E' hE']⟩,
          fun E hE => ⟨E₀, hE₀, ?_⟩⟩
        rw [((hexpl_eq hWF E).mp hE).2.2, hall E₀ hE₀, List.toFinset_nil, symmDiffCard_eq,
          symmDiff_self]
        exact Nat.zero_le _
      · have hgood : ¬((∀ c ∈ x.kb, isEmptyRel c.rel = false) ∧ x.M = []) := by
          rintro ⟨h1, h2⟩; exact hcond ⟨by simpa using h1, List.isEmpty_iff.mpr h2⟩
        rw [List.isEmpty_iff] at hcase
        refine ⟨hWF, (fun E' hE' => by rw [hcase] at hE'; exact nomatch hE'),
          fun E hE => (hgood ⟨((hexpl_eq hWF E).mp hE).1, ((hexpl_eq hWF E).mp hE).2.1⟩).elim⟩
    · rintro ⟨hWF, hS_ok, hrep⟩
      refine ⟨hWF, ?_⟩
      split_ifs with hcond
      · have hgood : (∀ c ∈ x.kb, isEmptyRel c.rel = false) ∧ x.M = [] :=
          ⟨by simpa using hcond.1, List.isEmpty_iff.mp hcond.2⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
          List.all_eq_true, List.isEmpty_iff]
        obtain ⟨E₀, hE₀, _⟩ := hrep ∅ ((hexpl_eq hWF ∅).mpr ⟨hgood.1, hgood.2, rfl⟩)
        refine ⟨⟨E₀, hE₀⟩, fun E' hE' => ?_⟩
        have hnil := ((hexpl_eq hWF E'.toFinset).mp (hS_ok E' hE')).2.2
        simpa [List.toFinset_eq_empty_iff] using hnil
      · have hgood : ¬((∀ c ∈ x.kb, isEmptyRel c.rel = false) ∧ x.M = []) := by
          rintro ⟨h1, h2⟩; exact hcond ⟨by simpa using h1, List.isEmpty_iff.mpr h2⟩
        rw [List.isEmpty_iff]
        cases hS : x.S with
        | nil => rfl
        | cons E₀ _ =>
          have h := (hexpl_eq hWF E₀.toFinset).mp (hS_ok E₀ (hS ▸ List.mem_cons_self))
          exact (hgood ⟨h.1, h.2.1⟩).elim

/-! ### Polymorphism Witnesses for Theorem 4.9 -/

/-- `gEP(x, y, z) = x || (y && !z)` preserves `langEPMinus` and rejects `impRel`. -/
private def gEP : (Fin 3 → Bool) → Bool := fun f => f 0 || (f 1 && !f 2)

/-- `gEN(x, y, z) = x && (y || !z)` preserves `langENMinus` and rejects `impRel`. -/
private def gEN : (Fin 3 → Bool) → Bool := fun f => f 0 && (f 1 || !f 2)

/-- Binary disjunction preserves `langEPMinus` and rejects `dupRel`, `neqRel`, `even4Rel`. -/
private def orOp : (Fin 2 → Bool) → Bool := fun f => f 0 || f 1

/-- Binary conjunction preserves `langENMinus` and rejects `dupRel`, `neqRel`, `even4Rel`. -/
private def andOp : (Fin 2 → Bool) → Bool := fun f => f 0 && f 1

private theorem gEP_preserves_langEPMinus : gEP ∈ (polClone langEPMinus).operations 3 := by
  refine ⟨by omega, fun R hR ts hts => ?_⟩
  rcases hR with rfl | ⟨k, rfl⟩
  · change gEP (fun j => ts j ⟨0, Nat.zero_lt_one⟩) = false
    simp [gEP, show ∀ j, ts j ⟨0, Nat.zero_lt_one⟩ = false from hts]
  · obtain ⟨i, hi⟩ := hts 0
    exact ⟨i, by simp [gEP, hi]⟩

private theorem gEN_preserves_langENMinus : gEN ∈ (polClone langENMinus).operations 3 := by
  refine ⟨by omega, fun R hR ts hts => ?_⟩
  rcases hR with rfl | ⟨k, rfl⟩
  · change gEN (fun j => ts j ⟨0, Nat.zero_lt_one⟩) = true
    simp [gEN, show ∀ j, ts j ⟨0, Nat.zero_lt_one⟩ = true from hts]
  · obtain ⟨i, hi⟩ := hts 0
    exact ⟨i, by simp [gEN, hi]⟩

private theorem orOp_preserves_langEPMinus : orOp ∈ (polClone langEPMinus).operations 2 := by
  refine ⟨by omega, fun R hR ts hts => ?_⟩
  rcases hR with rfl | ⟨k, rfl⟩
  · change orOp (fun j => ts j ⟨0, Nat.zero_lt_one⟩) = false
    simp [orOp, show ∀ j, ts j ⟨0, Nat.zero_lt_one⟩ = false from hts]
  · obtain ⟨i, hi⟩ := hts 0
    exact ⟨i, by simp [orOp, hi]⟩

private theorem andOp_preserves_langENMinus : andOp ∈ (polClone langENMinus).operations 2 := by
  refine ⟨by omega, fun R hR ts hts => ?_⟩
  rcases hR with rfl | ⟨k, rfl⟩
  · change andOp (fun j => ts j ⟨0, Nat.zero_lt_one⟩) = true
    simp [andOp, show ∀ j, ts j ⟨0, Nat.zero_lt_one⟩ = true from hts]
  · obtain ⟨i, hi⟩ := hts 0
    exact ⟨i, by simp [andOp, hi]⟩

/-- Helper: if `op` preserves `Δ` and fails to preserve `R ∈ clos Γ`, then `¬(Γ ⊆ closNeq Δ)`. -/
private theorem not_subset_closNeq_of_poly {Γ Δ : Set BooleanRelation} {k : ℕ}
    {op : (Fin k → Bool) → Bool} {R : BooleanRelation}
    (hpres : op ∈ (polClone Δ).operations k) (hR : R ∈ clos Γ)
    (hfail : ¬IsPolymorphism op R.rel) :
    ¬(Γ ⊆ closNeq Δ) := by
  intro hsub
  have hcl : clos Γ ⊆ clos Δ :=
    (clos_mono (hsub.trans (closNeq_subset_clos Δ))).trans (le_of_eq (clos_idem Δ))
  exact hfail (mem_clos_iff_polymorphisms.mp (hcl hR) k op hpres)

private theorem not_preserves_gEP_imp : ¬IsPolymorphism gEP impRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![false, false]
    | ⟨1, _⟩ => ![true, true]
    | ⟨2, _⟩ => ![false, true])
    (fun j => by fin_cases j <;> change (_ = true → _ = true) <;> decide)
  have := hmem (by decide)
  exact absurd this (by decide)

private theorem not_preserves_gEN_imp : ¬IsPolymorphism gEN impRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![true, true]
    | ⟨1, _⟩ => ![false, false]
    | ⟨2, _⟩ => ![false, true])
    (fun j => by fin_cases j <;> change (_ = true → _ = true) <;> decide)
  have := hmem (by decide)
  exact absurd this (by decide)

private theorem not_preserves_orOp_dup : ¬IsPolymorphism orOp dupRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![true, false, false]
    | ⟨1, _⟩ => ![false, false, true]) (fun j => by fin_cases j <;> change (_ ∧ _) <;> decide)
  exact absurd hmem.1 (by decide)

private theorem not_preserves_andOp_dup : ¬IsPolymorphism andOp dupRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![true, true, false]
    | ⟨1, _⟩ => ![false, true, true]) (fun j => by fin_cases j <;> change (_ ∧ _) <;> decide)
  exact absurd hmem.2 (by decide)

private theorem not_preserves_orOp_neq : ¬IsPolymorphism orOp neqRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![false, true]
    | ⟨1, _⟩ => ![true, false]) (fun j => by fin_cases j <;> change (_ ≠ _) <;> decide)
  exact hmem rfl

private theorem not_preserves_andOp_neq : ¬IsPolymorphism andOp neqRel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![false, true]
    | ⟨1, _⟩ => ![true, false]) (fun j => by fin_cases j <;> change (_ ≠ _) <;> decide)
  exact hmem rfl

private theorem not_preserves_orOp_even4 : ¬IsPolymorphism orOp even4Rel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![true, true, false, false]
    | ⟨1, _⟩ => ![false, true, true, false])
    (fun j => by fin_cases j <;> change (_ = _) <;> decide)
  change _ = _ at hmem
  exact absurd hmem (by decide)

private theorem not_preserves_andOp_even4 : ¬IsPolymorphism andOp even4Rel.rel := by
  intro h
  have hmem := h (fun j => match j with
    | ⟨0, _⟩ => ![true, true, false, false]
    | ⟨1, _⟩ => ![false, true, true, false])
    (fun j => by fin_cases j <;> change (_ = _) <;> decide)
  change _ = _ at hmem
  exact absurd hmem (by decide)

private theorem coClone_IS12_subset_IE2 : coClone_IS12 ⊆ coClone_IE2 := by
  rw [coClone_IS12_eq, coClone_IE2_eq]
  refine (clos_mono ?_).trans (le_of_eq (clos_idem _))
  rintro R (rfl | ⟨k, rfl⟩)
  · exact subset_clos _ (Or.inl (Or.inr rfl))
  · -- `negClauseRel k (x₁,...,x_k) ↔ ∃ y, falseRel(y) ∧ hornClauseRel k (x₁,...,x_k, y)`!
    refine ⟨1,
      [⟨falseRel, Or.inl (Or.inl (Or.inl (Or.inl rfl))), fun _ => Sum.inr 0⟩,
       ⟨hornClauseRel k, Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)),
        fun i => if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr 0⟩],
      fun i => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ⟨i.castSucc, by
        change Fin k at i
        change (if h : (i.castSucc : Fin (k + 1)).val < k then _ else _) = _
        simp [i.isLt]; rfl⟩⟩,
      fun a => ?_⟩
    change (∃ i : Fin k, a i = false) ↔ _
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨fun _ => false, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rfl
      · left; refine ⟨i, ?_⟩
        change Sum.elim a (fun _ => false)
          (if h : (i.castSucc : Fin (k + 1)).val < k then
            Sum.inl ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else Sum.inr 0) = false
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        exact hi
    · rintro ⟨b, hb⟩
      have hb0 : b 0 = false := hb _ List.mem_cons_self
      have hhorn := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      change (∃ i : Fin k, Sum.elim a b
        (if h : (i.castSucc : Fin (k + 1)).val < k then
          Sum.inl ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else Sum.inr 0) = false) ∨
        Sum.elim a b (if h : (Fin.last k).val < k then
          Sum.inl ⟨(Fin.last k).val, h⟩ else Sum.inr 0) = true at hhorn
      rcases hhorn with ⟨i, hi⟩ | hlast
      · exact ⟨i, by simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at hi; exact hi⟩
      · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Sum.elim_inr] at hlast
        rw [hlast] at hb0; exact absurd hb0 (by decide)

private theorem coClone_IS02_subset_IV2 : coClone_IS02 ⊆ coClone_IV2 := by
  rw [coClone_IS02_eq, coClone_IV2_eq]
  refine (clos_mono ?_).trans (le_of_eq (clos_idem _))
  rintro R (rfl | ⟨k, rfl⟩)
  · exact subset_clos _ (Or.inl (Or.inl rfl))
  · -- `posClauseRel k (x₁,...,x_k) ↔ ∃ y, trueRel(y) ∧ dualHornClauseRel k (x₁,...,x_k, y)`!
    refine ⟨1,
      [⟨trueRel, Or.inl (Or.inl (Or.inl (Or.inr rfl))), fun _ => Sum.inr 0⟩,
       ⟨dualHornClauseRel k, Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)),
        fun i => if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr 0⟩],
      fun i => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ⟨i.castSucc, by
        change Fin k at i
        change (if h : (i.castSucc : Fin (k + 1)).val < k then _ else _) = _
        simp [i.isLt]; rfl⟩⟩,
      fun a => ?_⟩
    change (∃ i : Fin k, a i = true) ↔ _
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨fun _ => true, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rfl
      · left; refine ⟨i, ?_⟩
        change Sum.elim a (fun _ => true)
          (if h : (i.castSucc : Fin (k + 1)).val < k then
            Sum.inl ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else Sum.inr 0) = true
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        exact hi
    · rintro ⟨b, hb⟩
      have hb0 : b 0 = true := hb _ List.mem_cons_self
      have hdh := hb _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      change (∃ i : Fin k, Sum.elim a b
        (if h : (i.castSucc : Fin (k + 1)).val < k then
          Sum.inl ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else Sum.inr 0) = true) ∨
        Sum.elim a b (if h : (Fin.last k).val < k then
          Sum.inl ⟨(Fin.last k).val, h⟩ else Sum.inr 0) = false at hdh
      rcases hdh with ⟨i, hi⟩ | hlast
      · exact ⟨i, by simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at hi; exact hi⟩
      · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Sum.elim_inr] at hlast
        rw [hlast] at hb0; exact absurd hb0 (by decide)

/-- **Theorem 4.9** of `arXiv:2607.21183`: complete 5-way classical complexity classification of
`RepABDsub(Γ)`. -/
theorem theorem_RepABDsub_classification {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let Γ := langOf arity sem
    ((coClone_IN2 ⊆ clos Γ ∨ coClone_II0 ⊆ clos Γ) →
      PiPComplete 2 (encRepABDInstance encRel) (RepABDsub arity sem)) ∧
    (coClone_IN ⊆ clos Γ →
      coNPHard (encRepABDInstance encRel) (RepABDsub arity sem) ∧
      NPHard (encRepABDInstance encRel) (RepABDsub arity sem)) ∧
    ((coClone_IM ⊆ clos Γ ∨ coClone_ID ⊆ clos Γ ∨ coClone_IL ⊆ clos Γ) →
      IsSchaefer Γ →
      coNPComplete (encRepABDInstance encRel) (RepABDsub arity sem)) ∧
    ((clos Γ ⊆ coClone_IS12 ∨ clos Γ ⊆ coClone_IS02) →
      ¬(Γ ⊆ closNeq langEPMinus) → ¬(Γ ⊆ closNeq langENMinus) →
      coNPComplete (encRepABDInstance encRel) (RepABDsub arity sem)) ∧
    ((Γ ⊆ closNeq langEPMinus ∨ Γ ⊆ closNeq langENMinus) →
      RepABDsub arity sem ∈ P (encRepABDInstance encRel)) := by
  intro Γ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hco
    refine ⟨(lemma_PiP2_membership encRel arity sem).2, ?_⟩
    exact (sigmaPHard_compl (ABD_sigmaP2Hard_of_IN2_or_II0 encRel arity sem hco)).trans
      (lemma_ABD_to_RepABDsub encRel arity sem)
  · intro hIN
    have hdup : dupRel ∈ clos Γ := hIN (subset_clos _ rfl)
    have hnotEP := not_subset_closNeq_of_poly
      orOp_preserves_langEPMinus hdup not_preserves_orOp_dup
    have hnotEN := not_subset_closNeq_of_poly
      andOp_preserves_langENMinus hdup not_preserves_andOp_dup
    have heq : eqRel ∈ closNeq Γ := (lemma_nessp_nessn_equality hnotEP hnotEN).1
    exact ⟨lemma_RepABDsub_coNP_hard encRel arity sem heq,
      (ABD_coNPHard_and_paraCoNPHard_of_IN encRel arity sem hIN).1.compl.trans
        (lemma_ABD_to_RepABDsub encRel arity sem)⟩
  · intro hC hS
    have hmem := (lemma_sat_to_rep encRel arity sem
      (mem_P_CSPSAT_plus_of_isSchaefer encRel arity sem hS)).2
    have hnotEP : ¬(Γ ⊆ closNeq langEPMinus) := by
      rcases hC with hM | hD | hL
      · exact not_subset_closNeq_of_poly gEP_preserves_langEPMinus
          (hM (subset_clos _ rfl)) not_preserves_gEP_imp
      · exact not_subset_closNeq_of_poly orOp_preserves_langEPMinus
          (hD (subset_clos _ rfl)) not_preserves_orOp_neq
      · exact not_subset_closNeq_of_poly orOp_preserves_langEPMinus
          (hL (subset_clos _ rfl)) not_preserves_orOp_even4
    have hnotEN : ¬(Γ ⊆ closNeq langENMinus) := by
      rcases hC with hM | hD | hL
      · exact not_subset_closNeq_of_poly gEN_preserves_langENMinus
          (hM (subset_clos _ rfl)) not_preserves_gEN_imp
      · exact not_subset_closNeq_of_poly andOp_preserves_langENMinus
          (hD (subset_clos _ rfl)) not_preserves_andOp_neq
      · exact not_subset_closNeq_of_poly andOp_preserves_langENMinus
          (hL (subset_clos _ rfl)) not_preserves_andOp_even4
    exact ⟨hmem, lemma_RepABDsub_coNP_hard encRel arity sem
      (lemma_nessp_nessn_equality hnotEP hnotEN).1⟩
  · intro hD hnotEP hnotEN
    have hS : IsSchaefer Γ := by
      rcases hD with h12 | h02
      · exact Or.inl ((subset_clos Γ).trans (h12.trans coClone_IS12_subset_IE2))
      · exact Or.inr (Or.inr (Or.inl ((subset_clos Γ).trans (h02.trans coClone_IS02_subset_IV2))))
    exact ⟨(lemma_sat_to_rep encRel arity sem
        (mem_P_CSPSAT_plus_of_isSchaefer encRel arity sem hS)).2,
      lemma_RepABDsub_coNP_hard encRel arity sem
        (lemma_nessp_nessn_equality hnotEP hnotEN).1⟩
  · exact lemma_RepABDsub_inP encRel arity sem

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses (Section 4) -/

/-- Non-degenerate non-vacuity witness for **Theorem 4.5** and **Theorem 4.9**: the Horn
implication language `{x → y}` (`Unit` with arity 2) is Schaefer (`IsSchaefer`), satisfies
`coClone_IM ⊆ clos Γ` (hence `RepABD` and `RepABDsub` are both `coNP`-complete!), and has
concrete YES- and NO-instances. -/
theorem witness_classical_imp_coNPComplete :
    let impAr : Unit → ℕ := fun _ => 2
    let impSem : Unit → List Bool → Bool := fun _ bs =>
      match bs with | [x, y] => !x || y | _ => false
    let encU : Unit ↪ List Bool :=
      Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
    coNPComplete (encRepABDInstance encU) (RepABD impAr impSem) ∧
    coNPComplete (encRepABDInstance encU) (RepABDsub impAr impSem) := by
  intro impAr impSem encU
  have himp : langOf impAr impSem = {impRel} := by
    ext R; simp only [mem_langOf_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟩, rfl⟩; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (impSem () (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
        simp only [impSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
        cases a 0 <;> cases a 1 <;> decide
    · rintro rfl; refine ⟨(), ?_⟩; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (impSem () (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
        simp only [impSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
        cases a 0 <;> cases a 1 <;> decide
  have hIM : coClone_IM ⊆ clos (langOf impAr impSem) := by rw [himp, coClone_IM_eq]
  have hS : IsSchaefer (langOf impAr impSem) := by
    rw [himp]; left; rw [coClone_IE2_eq]
    rintro _ rfl
    refine ⟨0, [⟨hornClauseRel 1, Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)), Sum.inl⟩],
      fun i => ⟨_, List.mem_singleton_self _, ⟨i, rfl⟩⟩, fun a => ?_⟩
    simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff, Function.comp_def]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      change (∃ i : Fin 1, a i.castSucc = false) ∨ a (Fin.last 1) = true
      cases h0 : a ⟨0, by decide⟩
      · exact Or.inl ⟨0, h0⟩
      · exact Or.inr (h h0)
    · rintro ⟨_, hhorn⟩ h0
      rcases hhorn with ⟨i, hi⟩ | hlast
      · have hi0 : i = 0 := Subsingleton.elim _ _
        subst hi0; change a ⟨0, by decide⟩ = false at hi
        change a ⟨0, by decide⟩ = true at h0
        rw [h0] at hi; exact absurd hi (by decide)
      · exact hlast
  exact ⟨(theorem_RepABD_classification encU impAr impSem).2.2.1 (Or.inr (Or.inl hIM)) hS,
    (theorem_RepABDsub_classification encU impAr impSem).2.2.1 (Or.inl hIM) hS⟩

end Papers.arxiv_2607_21183
