module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GroupDistance
public import Papers.arxiv_2606_23162.OracleModel
public import Papers.arxiv_2606_23162.QuarterFarZ2
public import Papers.arxiv_2606_23162.SubclassDeciders
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PS-Model Case-2 Refutations and Universal Sub-Magma Coupling

Establishes the universal sub-magma PS-model coupling lemma and all Case-2 refutations of the
literal unpromised PS-model testing claims in `arXiv:2606.23162`:

1. **Universal Sub-Magma PS-Model Coupling (`ps_submagma_eval_le`)**: If `ι : G₂ → G₁` is an
   injective magma homomorphism, then for every PS-model program `P` making at most `B` queries on
   `G₂`, `(|G₂| / |G₁|) ^ B * psEval P op₂ a ≤ psEval P op₁ a`.
2. **Case-2 Refutation of Literal PS-Model `Theorem \ref{kkdd2}` (`main.tex:234`)**: Using
   `evenRankClass` (decided in `O(1)` time by `decideEvenRankProg`) and `ℤ_2^1 ↪ ℤ_2^2`, proves no
   one-sided PS-model tester (`PSTester` or halting `PSAlgo Bool`) exists for `evenRankClass` for
   any `0 < ε ≤ 1 / 4` and any query bound `q : ℕ → ℕ`.
3. **Case-2 Refutation of Sublinear Unpromised PS-Model Testers (`main.tex:75, 82-85, 360-363,
   505-512`)**: Using `GroupDistance.absorbingOp`, proves every unpromised PS-model tester for any
   class `𝒞` containing a size-`M` group (`M ≥ 16`) with `0 < ε ≤ 1 / 7` requires at least
   `(M + 1) / 2 = Ω(M)` queries, instantiated for `allAbelianClass`, `rankAtMostClass k` (`k ≥ 1`),
   `cyclicClass`, `pGroupClass p`, and `vectorSpaceClass p`.

## Main results

* `internElem_map_inj`, `ps_submagma_eval_le`, `psAlgo_eval_eq_of_halt`.
* `psModel_oneSidedTester_subclass_false`, `psAlgo_oneSidedTester_subclass_false`.
* `psModel_tester_omega_n`, `psAlgo_tester_omega_n`, `psModel_tester_allAbelian_omega_n`,
  `psAlgo_tester_allAbelian_omega_n`, `psModel_tester_cyclic_omega_n`,
  `psModel_tester_rankAtMost_omega_n`, `psModel_tester_pGroup_omega_n`,
  `psModel_tester_vectorSpace_omega_n`, `witness_psModel_refutations_nonvacuous`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Universal Sub-Magma PS-Model Coupling (`ps_submagma_eval_le`) -/

/-- Interning an element commutes with mapping the seen list along an injection `ι`. -/
theorem internElem_map_inj {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    (ι : G₂ → G₁) (hι : Function.Injective ι) (g : G₂) (seen : List G₂) :
    internElem (ι g) (seen.map ι) = ((internElem g seen).1, (internElem g seen).2.map ι) := by
  have hidx : (seen.map ι).idxOf (ι g) = seen.idxOf g := by
    induction seen with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.idxOf_cons]
      have hbeq : (ι a == ι g) = (a == g) := by
        cases h : (a == g)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          exact fun heq => h (hι heq)
        · simp only [beq_iff_eq] at h ⊢
          exact congrArg ι h
      rw [hbeq]
      cases (a == g) <;> simp [ih]
  simp only [internElem_eq_ite]
  rw [hidx, List.length_map]
  split_ifs
  · rfl
  · simp [List.map_append]

private theorem map_append_singleton_apply {α State : Type} {spec : PSQuery → Type}
    (p : PMF (α × State × OracleComp.Transcript spec)) (e : (q : PSQuery) × spec q)
    (a : α) (s' : State) (fresh : OracleComp.Transcript spec) :
    (p.map fun x => (x.1, x.2.1, x.2.2 ++ [e])) (a, s', fresh ++ [e]) = p (a, s', fresh) := by
  classical
  rw [PMF.map_apply]
  refine (tsum_congr fun ⟨a1, s1, t1⟩ => ?_).trans (tsum_ite_eq (a, s', fresh) p)
  have hiff : (a, s', fresh ++ [e]) = (a1, s1, t1 ++ [e]) ↔ (a1, s1, t1) = (a, s', fresh) := by
    simp only [Prod.mk.injEq, List.append_cancel_right_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩
  by_cases h : (a1, s1, t1) = (a, s', fresh)
  · simp [h, hiff.mpr h]
  · have h1 : (a, s', fresh ++ [e]) ≠ (a1, s1, t1 ++ [e]) := fun hc => h (hiff.mp hc)
    simp [h, h1]

private theorem map_append_singleton_apply_ne {α State : Type} {spec : PSQuery → Type}
    (p : PMF (α × State × OracleComp.Transcript spec)) (e₁ e₂ : (q : PSQuery) × spec q)
    (hne : e₁ ≠ e₂) (a : α) (s' : State) (fresh : OracleComp.Transcript spec) :
    (p.map fun x => (x.1, x.2.1, x.2.2 ++ [e₁])) (a, s', fresh ++ [e₂]) = 0 := by
  classical
  rw [PMF.map_apply]
  refine (tsum_congr fun ⟨a1, s1, t1⟩ => ?_).trans tsum_zero
  have hne' : (a, s', fresh ++ [e₂]) ≠ (a1, s1, t1 ++ [e₁]) := by
    intro h
    have hl : fresh ++ [e₂] = t1 ++ [e₁] := congrArg (fun z => z.2.2) h
    have hlast : (fresh ++ [e₂]).getLast? = (t1 ++ [e₁]).getLast? := congrArg List.getLast? hl
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hlast
    exact hne hlast.symm
  simp only [hne', ↓reduceIte]

private theorem map_append_singleton_apply_nil {α State : Type} {spec : PSQuery → Type}
    (p : PMF (α × State × OracleComp.Transcript spec)) (e : (q : PSQuery) × spec q)
    (a : α) (s' : State) :
    (p.map fun x => (x.1, x.2.1, x.2.2 ++ [e])) (a, s', []) = 0 := by
  classical
  rw [PMF.map_apply]
  refine (tsum_congr fun ⟨a1, s1, t1⟩ => ?_).trans tsum_zero
  have hne : (a, s', ([] : OracleComp.Transcript spec)) ≠ (a1, s1, t1 ++ [e]) := by
    intro h
    have hl : ([] : OracleComp.Transcript spec) = t1 ++ [e] := congrArg (fun z => z.2.2) h
    exact List.append_ne_nil_of_right_ne_nil t1 (List.cons_ne_nil e []) hl.symm
  simp only [hne, ↓reduceIte]

private theorem ps_submagma_transcript_le {G₁ G₂ : Type} [Fintype G₁] [Fintype G₂]
    [Nonempty G₁] [Nonempty G₂] [DecidableEq G₁] [DecidableEq G₂]
    (op₁ : G₁ → G₁ → G₁) (op₂ : G₂ → G₂ → G₂) (ι : G₂ → G₁)
    (hι : Function.Injective ι) (hmap : ∀ x y : G₂, ι (op₂ x y) = op₁ (ι x) (ι y))
    {α : Type} (P : ProbOracleComp psSpec α) :
    let c : ENNReal := (Fintype.card G₂ : ENNReal) / (Fintype.card G₁ : ENNReal)
    ∀ (seen : List G₂) (a : α) (seen' : List G₂) (tr : OracleComp.Transcript psSpec),
      c ^ tr.length *
        ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₂)) P (seen, [])
          (a, seen', tr) ≤
      ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁)) P (seen.map ι, [])
        (a, seen'.map ι, tr) := by
  intro c
  have hcardLe : Fintype.card G₂ ≤ Fintype.card G₁ := Fintype.card_le_of_injective ι hι
  have hcLe1 : c ≤ 1 := by
    have hpos1 : (Fintype.card G₁ : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos1) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hcardLe
  have hmulCard : c * (Fintype.card G₂ : ENNReal)⁻¹ = (Fintype.card G₁ : ENNReal)⁻¹ := by
    have hpos2 : (Fintype.card G₂ : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    have htop2 : (Fintype.card G₂ : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    dsimp only [c]
    rw [div_eq_mul_inv, mul_comm (Fintype.card G₂ : ENNReal), mul_assoc,
      ENNReal.mul_inv_cancel hpos2 htop2, mul_one]
  induction P using ProbOracleComp.induction with
  | pure b =>
    intro seen a seen' tr
    simp only [ProbOracleComp.runWith_pure, PMF.pure_apply]
    by_cases h1 : (a, seen', tr) = (b, seen, [])
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h1
      simp
    · simp [h1]
  | sample_bind n cont ih =>
    intro seen a seen' tr
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_assoc, mul_comm (c ^ tr.length), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih i seen a seen' tr) bot_le
  | query_bind q cont ih =>
    intro seen a seen' tr
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query,
      PMF.bind_apply, PMF.bind_apply]
    cases tr using List.reverseRecOn with
    | nil =>
      have hzero : ∀ x : psSpec q × List G₂ × OracleComp.Transcript psSpec,
          OracleComp.withTranscript (psHandler op₂) q (seen, []) x *
            ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₂)) (cont x.1) x.2
              (a, seen', []) = 0 := by
        rintro ⟨ans, s1, t1⟩
        by_cases hm :
            (ans, s1, t1) ∈ (OracleComp.withTranscript (psHandler op₂) q (seen, [])).support
        · rw [OracleComp.withTranscript, PMF.mem_support_map_iff] at hm
          obtain ⟨⟨ans', s1'⟩, _, hEq⟩ := hm
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl, rfl⟩ := hEq
          rw [ProbOracleComp.run_interpret_withTranscript_append,
            map_append_singleton_apply_nil, mul_zero]
        · rw [PMF.mem_support_iff, not_not] at hm; rw [hm, zero_mul]
      rw [tsum_congr hzero, tsum_zero, mul_zero]; exact bot_le
    | append_singleton fresh e =>
      rw [List.length_append, List.length_singleton, pow_succ']
      cases q with
      | mul i j =>
        simp only [OracleComp.withTranscript, psHandler_mul]
        rw [List.getElem?_map]
        cases hi : seen[i]? with
        | none =>
          simp only [Option.map_none, PMF.map, PMF.pure_bind, Function.comp_apply,
            PMF.pure_apply, ite_mul, zero_mul, one_mul, tsum_ite_eq]
          conv_lhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
          conv_rhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
          by_cases he : (⟨PSQuery.mul i j, none⟩ : (q : PSQuery) × psSpec q) = e
          · subst he
            rw [map_append_singleton_apply, map_append_singleton_apply]
            calc c * c ^ fresh.length * _
                ≤ 1 * c ^ fresh.length * _ := by gcongr
              _ = c ^ fresh.length * _ := by rw [one_mul]
              _ ≤ _ := ih none seen a seen' fresh
          · rw [map_append_singleton_apply_ne _ _ _ he, mul_zero]; exact bot_le
        | some x =>
          rw [List.getElem?_map]
          cases hj : seen[j]? with
          | none =>
            simp only [Option.map_some, Option.map_none, PMF.map, PMF.pure_bind,
              Function.comp_apply, PMF.pure_apply, ite_mul, zero_mul, one_mul, tsum_ite_eq]
            conv_lhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
            conv_rhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
            by_cases he : (⟨PSQuery.mul i j, none⟩ : (q : PSQuery) × psSpec q) = e
            · subst he
              rw [map_append_singleton_apply, map_append_singleton_apply]
              calc c * c ^ fresh.length * _
                  ≤ 1 * c ^ fresh.length * _ := by gcongr
                _ = c ^ fresh.length * _ := by rw [one_mul]
                _ ≤ _ := ih none seen a seen' fresh
            · rw [map_append_singleton_apply_ne _ _ _ he, mul_zero]; exact bot_le
          | some y =>
            simp only [Option.map_some, PMF.map, PMF.pure_bind, Function.comp_apply,
              PMF.pure_apply, ite_mul, zero_mul, one_mul, tsum_ite_eq]
            rw [← hmap x y, internElem_map_inj ι hι (op₂ x y) seen]
            conv_lhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
            conv_rhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
            set r := internElem (op₂ x y) seen
            by_cases he : (⟨PSQuery.mul i j, some r.1⟩ : (q : PSQuery) × psSpec q) = e
            · subst he
              rw [map_append_singleton_apply, map_append_singleton_apply]
              calc c * c ^ fresh.length * _
                  ≤ 1 * c ^ fresh.length * _ := by gcongr
                _ = c ^ fresh.length * _ := by rw [one_mul]
                _ ≤ _ := ih (some r.1) r.2 a seen' fresh
            · rw [map_append_singleton_apply_ne _ _ _ he, mul_zero]; exact bot_le
      | sample =>
        have hBindMap : ∀ (G : Type) [Fintype G] [Nonempty G] [DecidableEq G]
            (op : G → G → G) (sn : List G) (a' : α) (sn' : List G),
            (∑' x : ℕ × List G × OracleComp.Transcript psSpec,
              OracleComp.withTranscript (psHandler op) .sample (sn, []) x *
                ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) (cont x.1) x.2
                  (a', sn', fresh ++ [e])) =
            ∑ g : G, (Fintype.card G : ENNReal)⁻¹ *
              let r := internElem g sn
              ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op))
                (cont r.1) (r.2, [⟨.sample, r.1⟩]) (a', sn', fresh ++ [e]) := by
          intro G _ _ _ op sn a' sn'
          have h1 : (∑' x : ℕ × List G × OracleComp.Transcript psSpec,
              OracleComp.withTranscript (psHandler op) .sample (sn, []) x *
                ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) (cont x.1) x.2
                  (a', sn', fresh ++ [e])) =
              ((OracleComp.withTranscript (psHandler op) .sample (sn, [])).bind fun x =>
                ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) (cont x.1) x.2)
                (a', sn', fresh ++ [e]) := (PMF.bind_apply _ _ _).symm
          rw [h1]
          simp only [OracleComp.withTranscript, psHandler_sample]
          rw [PMF.map_comp, PMF.bind_map, PMF.bind_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Probability.PMF.uniformOfFintype_apply]; rfl
        rw [hBindMap G₂ op₂ seen a seen', hBindMap G₁ op₁ (seen.map ι) a (seen'.map ι),
          Finset.mul_sum]
        have hSub : Finset.univ.image ι ⊆ (Finset.univ : Finset G₁) := Finset.subset_univ _
        have hLeImg :
            (∑ g : G₂, (Fintype.card G₁ : ENNReal)⁻¹ *
              let r := internElem (ι g) (seen.map ι)
              ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁))
                (cont r.1) (r.2, [⟨.sample, r.1⟩]) (a, seen'.map ι, fresh ++ [e])) ≤
            ∑ h : G₁, (Fintype.card G₁ : ENNReal)⁻¹ *
              let r := internElem h (seen.map ι)
              ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁))
                (cont r.1) (r.2, [⟨.sample, r.1⟩]) (a, seen'.map ι, fresh ++ [e]) := by
          calc _ = ∑ h ∈ Finset.univ.image ι, (Fintype.card G₁ : ENNReal)⁻¹ *
                let r := internElem h (seen.map ι)
                ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁))
                  (cont r.1) (r.2, [⟨.sample, r.1⟩]) (a, seen'.map ι, fresh ++ [e]) := by
                rw [Finset.sum_image (fun x _ y _ h => hι h)]
            _ ≤ _ := Finset.sum_le_sum_of_subset hSub
        refine le_trans ?_ hLeImg
        refine Finset.sum_le_sum fun g _ => ?_
        dsimp only
        rw [internElem_map_inj ι hι g seen]
        conv_lhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
        conv_rhs => rw [ProbOracleComp.run_interpret_withTranscript_append]
        set r := internElem g seen
        by_cases he : (⟨PSQuery.sample, r.1⟩ : (q : PSQuery) × psSpec q) = e
        · subst he
          rw [map_append_singleton_apply, map_append_singleton_apply]
          set v2 := ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₂))
            (cont r.1) (r.2, []) (a, seen', fresh)
          calc c * c ^ fresh.length * ((Fintype.card G₂ : ENNReal)⁻¹ * v2)
              = (c * (Fintype.card G₂ : ENNReal)⁻¹) * (c ^ fresh.length * v2) := by ring
            _ = (Fintype.card G₁ : ENNReal)⁻¹ * (c ^ fresh.length * v2) := by rw [hmulCard]
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih r.1 r.2 a seen' fresh) bot_le
        · rw [map_append_singleton_apply_ne _ _ _ he, mul_zero, mul_zero]; exact bot_le

/-- **Universal Sub-Magma PS-Model Coupling**: If `ι : G₂ → G₁` is an injective magma homomorphism
and `P` makes at most `B` PS-model queries on `(G₂, op₂)`, then every outcome probability scales by
at least `(|G₂| / |G₁|) ^ B` when `P` is run on `(G₁, op₁)`. -/
theorem ps_submagma_eval_le {G₁ G₂ : Type} [Fintype G₁] [Fintype G₂]
    [Nonempty G₁] [Nonempty G₂] [DecidableEq G₁] [DecidableEq G₂]
    (op₁ : G₁ → G₁ → G₁) (op₂ : G₂ → G₂ → G₂) (ι : G₂ → G₁)
    (hι : Function.Injective ι) (hmap : ∀ x y : G₂, ι (op₂ x y) = op₁ (ι x) (ι y))
    {α : Type} (P : ProbOracleComp psSpec α) {B : ℕ}
    (hB : PSTranscriptBounded P op₂ B) (a : α) :
    ((Fintype.card G₂ : ENNReal) / (Fintype.card G₁ : ENNReal)) ^ B * psEval P op₂ a ≤
      psEval P op₁ a := by
  classical
  set c : ENNReal := (Fintype.card G₂ : ENNReal) / (Fintype.card G₁ : ENNReal)
  have hcLe1 : c ≤ 1 := by
    have hpos1 : (Fintype.card G₁ : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos1) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast Fintype.card_le_of_injective ι hι
  have hEvalSum : ∀ (G : Type) [Fintype G] [Nonempty G] [DecidableEq G] (op : G → G → G),
      psEval P op a =
        ∑' p : List G × OracleComp.Transcript psSpec,
          ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], [])
            (a, p.1, p.2) := by
    intro G _ _ _ op
    rw [psEval_eq, ← ProbOracleComp.run_interpret_withTranscript (psHandler op) P [] [],
      PMF.map_comp, PMF.map_apply]
    have h0 : (∑' x : α × List G × OracleComp.Transcript psSpec,
        if a = (Prod.fst ∘ fun z : α × List G × OracleComp.Transcript psSpec => (z.1, z.2.1)) x
        then ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], []) x
        else 0) =
        ∑' x : α × List G × OracleComp.Transcript psSpec,
          if a = x.1 then
            ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], []) x
          else 0 := tsum_congr fun _ => rfl
    rw [h0, tsum_prod']
    have h2 : ∀ x : α,
        (∑' p : List G × OracleComp.Transcript psSpec,
          if a = x then
            ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], [])
              (x, p.1, p.2)
          else 0) =
        if x = a then
          ∑' p : List G × OracleComp.Transcript psSpec,
            ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P ([], [])
              (a, p.1, p.2)
        else 0 := by
      intro x
      by_cases h : x = a
      · subst h; simp
      · simp [Ne.symm h, h]
    rw [tsum_congr h2, tsum_ite_eq]
  rw [hEvalSum G₂ op₂, hEvalSum G₁ op₁, ← ENNReal.tsum_mul_left]
  let f : List G₂ × OracleComp.Transcript psSpec → List G₁ × OracleComp.Transcript psSpec :=
    fun p => (p.1.map ι, p.2)
  have hfInj : Function.Injective f := by
    rintro ⟨s1, t1⟩ ⟨s2, t2⟩ hEq
    simp only [f, Prod.mk.injEq] at hEq
    exact Prod.ext ((List.map_injective_iff.mpr hι) hEq.1) hEq.2
  calc ∑' p : List G₂ × OracleComp.Transcript psSpec,
        c ^ B * ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₂)) P ([], [])
          (a, p.1, p.2)
      ≤ ∑' p : List G₂ × OracleComp.Transcript psSpec,
          ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁)) P ([], [])
            (a, (f p).1, (f p).2) := by
        refine tsum_le_tsum fun ⟨s', tr⟩ => ?_
        by_cases hm : (a, s', tr) ∈
            (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₂)) P ([], [])).support
        · have hlen : tr.length ≤ B := hB a s' tr hm
          have hpow : c ^ B ≤ c ^ tr.length := pow_le_pow_of_le_one bot_le hcLe1 hlen
          have hstep := ps_submagma_transcript_le op₁ op₂ ι hι hmap P [] a s' tr
          exact (mul_le_mul_of_nonneg_right hpow bot_le).trans (by simpa [f] using hstep)
        · rw [PMF.mem_support_iff, not_not] at hm
          rw [hm, mul_zero]; exact bot_le
    _ ≤ ∑' q : List G₁ × OracleComp.Transcript psSpec,
          ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁)) P ([], [])
            (a, q.1, q.2) :=
        tsum_comp_le_tsum_of_injective hfInj fun q =>
          ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op₁)) P ([], [])
            (a, q.1, q.2)

private theorem psAlgo_runQueries_mono_some {α : Type} (A : PSAlgo α) (st : A.State)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) (seen : List G) (a : α) (seen' : List G) :
    ProbOracleComp.runWith (psHandler op) (A.runQueries k₁ st) seen (some a, seen') ≤
      ProbOracleComp.runWith (psHandler op) (A.runQueries k₂ st) seen (some a, seen') := by
  induction k₁ generalizing k₂ st seen with
  | zero =>
    simp [PSAlgo.runQueries_zero, ProbOracleComp.runWith_pure, PMF.pure_apply]
  | succ k₁ ih =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    simp only [PSAlgo.runQueries_succ]
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun res => ?_
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    cases res with
    | inl out => rfl
    | inr p =>
      rcases p with ⟨q, cont⟩
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun x =>
        mul_le_mul_of_nonneg_left (ih (cont x.1) (by omega) x.2) bot_le

private theorem psAlgo_eval_mono_some {α : Type} (A : PSAlgo α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] (op : G → G → G) (a : α) :
    psEval (A.run k₁) op (some a) ≤ psEval (A.run k₂) op (some a) := by
  classical
  rw [psEval_eq, psEval_eq, PSAlgo.run_eq, PSAlgo.run_eq,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
    PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun st => mul_le_mul_of_nonneg_left ?_ bot_le
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun ⟨x1, x2⟩ => ?_
  dsimp only
  split_ifs with h
  · subst h; exact psAlgo_runQueries_mono_some A st hk op [] a x2
  · exact bot_le

/-- Once a `PSAlgo` halts with probability `1` within `k₁` queries, increasing the budget to
`k₂ ≥ k₁` does not change any output probability. -/
theorem psAlgo_eval_eq_of_halt {α : Type} (A : PSAlgo α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] (op : G → G → G)
    (hhalt : psEval (A.run k₁) op none = 0) (a : α) :
    psEval (A.run k₂) op (some a) = psEval (A.run k₁) op (some a) := by
  classical
  have hle : psEval (A.run k₁) op (some a) ≤ psEval (A.run k₂) op (some a) :=
    psAlgo_eval_mono_some A hk op a
  by_contra hne
  have hlt : psEval (A.run k₁) op (some a) < psEval (A.run k₂) op (some a) :=
    lt_of_le_of_ne hle (Ne.symm hne)
  have hsum1 : ∑' b : Option α, psEval (A.run k₁) op b = 1 := PMF.tsum_coe _
  have hsum2 : ∑' b : Option α, psEval (A.run k₂) op b = 1 := PMF.tsum_coe _
  have hle_all : ∀ b : Option α, psEval (A.run k₁) op b ≤ psEval (A.run k₂) op b := fun b => by
    cases b with
    | none => rw [hhalt]; exact bot_le
    | some x => exact psAlgo_eval_mono_some A hk op x
  have hlt_sum : ∑' b : Option α, psEval (A.run k₁) op b <
      ∑' b : Option α, psEval (A.run k₂) op b := by
    have hsplit : ∀ p : PMF (Option α),
        ∑' b : Option α, p b = p (some a) + ∑' b : Option α, if b = some a then 0 else p b := by
      intro p
      have h1 : ∀ b, p b = (if b = some a then p b else 0) + (if b = some a then 0 else p b) := by
        intro b; split_ifs <;> simp
      conv_lhs => rw [tsum_congr h1, tsum_add, tsum_ite_eq]
    rw [hsplit (psEval (A.run k₁) op), hsplit (psEval (A.run k₂) op)]
    have hrest : (∑' b : Option α, if b = some a then 0 else psEval (A.run k₁) op b) ≤
        ∑' b : Option α, if b = some a then 0 else psEval (A.run k₂) op b :=
      tsum_le_tsum fun b => by by_cases hb : b = some a <;> simp [hb, hle_all b]
    have hfin : (∑' b : Option α, if b = some a then 0 else psEval (A.run k₁) op b) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc _ ≤ ∑' b : Option α, psEval (A.run k₁) op b :=
            tsum_le_tsum fun b => by by_cases hb : b = some a <;> simp [hb]
        _ = 1 := hsum1
    exact ENNReal.add_lt_add_of_lt_of_le hfin hlt hrest
  rw [hsum1, hsum2] at hlt_sum
  exact lt_irrefl _ hlt_sum

/-! ### Case-2 PS-Model Refutations (`Theorem \ref{kkdd2}`, Intro Thms 1.1–1.2, `TestAbelian`) -/

/-- **Case-2 Refutation of Literal PS-Model `Theorem \ref{kkdd2}` (`main.tex:234`)**: Even though
`evenRankClass` is isomorphism-closed (`isIsoClosed_evenRankClass`) and admits an explicit
`O(1)`-time pure-RAM invariant-factor decider (`evenRank_ramDecider`), NO one-sided PS-model tester
(`PSTester`) exists for `evenRankClass` for any `0 < ε ≤ 1 / 4` and ANY query bound `q : ℕ → ℕ`. -/
theorem psModel_oneSidedTester_subclass_false {ε : ℝ} (_hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (T : PSTester) (q : ℕ → ℕ) : ¬ IsPSOneSidedTester T evenRankClass ε q := by
  intro hT
  let e1 : (Fin 1 → Multiplicative (ZMod 2)) ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  let e2 : (Fin 2 → Multiplicative (ZMod 2)) ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let op1 : Fin 2 → Fin 2 → Fin 2 := transportOp (fun x y => x * y) e1
  let op2 : Fin 4 → Fin 4 → Fin 4 := transportOp (fun x y => x * y) e2
  have hFar1 : IsFarFromClass evenRankClass op1 ε := by
    have h14 := z2Odd_vs_evenRank_quarter_far (m := 1) le_rfl e1
    rw [isFarFromClass_iff] at h14 ⊢
    intro op' hop'
    have h : (1 / 4 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2 ≤ (hammingDist op1 op' : ℝ) :=
      isFarFromOp_iff.mp (h14 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hIn2 : InClass evenRankClass op2 := by
    rw [inClass_iff]
    refine ⟨transportCommGroup e2, fun x y => (transportCommGroup_mul e2 x y), ?_⟩
    have hrank : groupRank (Fin 2 → Multiplicative (ZMod 2)) = 2 :=
      groupRank_prod_zmod_of_dvd (fun _ : Fin 2 => 2) (fun _ => le_rfl) (fun _ _ => dvd_refl 2)
    have hInG : InClassGroup evenRankClass (OnGroup (transportCommGroup e2)) := by
      rw [inClassGroup_evenRankClass_iff, ← groupRank_congr (transportCommMulEquiv e2), hrank]
      exact even_two
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInG
    exact isIsoClosed_evenRankClass.of_mulEquiv H (transportCommGroup e2) eH.symm hH
  have hRej : psAcceptProb T op1 ≤ 1 / 3 := hT.reject 2 op1 hFar1
  have hAcc : psAcceptProb T op2 = 1 := hT.accept 4 op2 hIn2
  let emb : (Fin 1 → Multiplicative (ZMod 2)) → (Fin 2 → Multiplicative (ZMod 2)) :=
    fun v j => if j.val = 0 then v 0 else 1
  have hembInj : Function.Injective emb := by
    intro u v h; ext j; fin_cases j
    simpa [emb] using congrFun h 0
  have hembMul : ∀ x y, emb (x * y) = emb x * emb y := fun x y => by
    ext j; simp only [emb, Pi.mul_apply]; split_ifs <;> simp
  let ι : Fin 2 → Fin 4 := fun x => e2 (emb (e1.symm x))
  have hιInj : Function.Injective ι :=
    e2.injective.comp (hembInj.comp e1.symm.injective)
  have hιMap : ∀ x y : Fin 2, ι (op1 x y) = op2 (ι x) (ι y) := fun x y => by
    simp only [ι, op1, op2, transportOp_apply, Equiv.symm_apply_apply, hembMul]
  have hc := ps_submagma_eval_le op2 op1 ι hιInj hιMap T (hT.queryBounded 2 op1) false
  have hSumBool : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      psEval T op true + psEval T op false = 1 := fun n _ op => by
    have h := PMF.tsum_coe (psEval T op)
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  have hFalse1Pos : (0 : ENNReal) < psEval T op1 false := by
    by_contra h0
    have hz : psEval T op1 false = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have ht1 : psEval T op1 true = 1 := by simpa [hz] using hSumBool 2 op1
    rw [psAcceptProb_eq, ht1, ENNReal.toReal_one] at hRej
    linarith
  have hRatioPos : (0 : ENNReal) <
      ((Fintype.card (Fin 2) : ENNReal) / (Fintype.card (Fin 4) : ENNReal)) ^ (q 2) := by
    simp only [Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.div_pos (by norm_num) (by norm_num)) _
  have hFalse2Pos : (0 : ENNReal) < psEval T op2 false :=
    lt_of_lt_of_le (ENNReal.mul_pos hRatioPos.ne' hFalse1Pos.ne') hc
  have hTrue2 : psEval T op2 true = 1 := by
    rw [psAcceptProb_eq] at hAcc
    have hle1 : psEval T op2 true ≤ 1 := PMF.coe_le_one _ _
    have hneTop : psEval T op2 true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [← ENNReal.ofReal_toReal hneTop, hAcc, ENNReal.ofReal_one]
  have hsum2 := hSumBool 4 op2
  rw [hTrue2] at hsum2
  have hFalse2Zero : psEval T op2 false = 0 := by
    have h := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum2 :
      (1 : ENNReal) + psEval T op2 false = 1 + 0)
    exact h
  exact hFalse2Pos.ne' hFalse2Zero

/-- **Case-2 Refutation of Literal PS-Model `Theorem \ref{kkdd2}` for Unbounded `PSAlgo Bool`**:
No halting `PSAlgo Bool` with `q 2 ≤ q 4` is a one-sided PS-model tester for `evenRankClass` for
any `0 < ε ≤ 1 / 4`. -/
theorem psAlgo_oneSidedTester_subclass_false {ε : ℝ} (_hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (A : PSAlgo Bool) (q : ℕ → ℕ) (hq : q 2 ≤ q 4)
    (hhalt : ∀ (op : Fin 2 → Fin 2 → Fin 2), psEval (A.run (q 2)) op none = 0) :
    ¬ IsPSAlgoOneSidedTester A evenRankClass ε q := by
  intro hA
  let e1 : (Fin 1 → Multiplicative (ZMod 2)) ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
  let e2 : (Fin 2 → Multiplicative (ZMod 2)) ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let op1 : Fin 2 → Fin 2 → Fin 2 := transportOp (fun x y => x * y) e1
  let op2 : Fin 4 → Fin 4 → Fin 4 := transportOp (fun x y => x * y) e2
  have hFar1 : IsFarFromClass evenRankClass op1 ε := by
    have h14 := z2Odd_vs_evenRank_quarter_far (m := 1) le_rfl e1
    rw [isFarFromClass_iff] at h14 ⊢
    intro op' hop'
    have h : (1 / 4 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 2 ≤ (hammingDist op1 op' : ℝ) :=
      isFarFromOp_iff.mp (h14 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hIn2 : InClass evenRankClass op2 := by
    rw [inClass_iff]
    refine ⟨transportCommGroup e2, fun x y => (transportCommGroup_mul e2 x y), ?_⟩
    have hrank : groupRank (Fin 2 → Multiplicative (ZMod 2)) = 2 :=
      groupRank_prod_zmod_of_dvd (fun _ : Fin 2 => 2) (fun _ => le_rfl) (fun _ _ => dvd_refl 2)
    have hInG : InClassGroup evenRankClass (OnGroup (transportCommGroup e2)) := by
      rw [inClassGroup_evenRankClass_iff, ← groupRank_congr (transportCommMulEquiv e2), hrank]
      exact even_two
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInG
    exact isIsoClosed_evenRankClass.of_mulEquiv H (transportCommGroup e2) eH.symm hH
  have hRej : psAlgoAcceptProb A op1 (q 2) ≤ 1 / 3 := hA.reject 2 op1 hFar1
  have hAcc : psAlgoAcceptProb A op2 (q 4) = 1 := hA.accept 4 op2 hIn2
  let emb : (Fin 1 → Multiplicative (ZMod 2)) → (Fin 2 → Multiplicative (ZMod 2)) :=
    fun v j => if j.val = 0 then v 0 else 1
  have hembInj : Function.Injective emb := by
    intro u v h; ext j; fin_cases j
    simpa [emb] using congrFun h 0
  have hembMul : ∀ x y, emb (x * y) = emb x * emb y := fun x y => by
    ext j; simp only [emb, Pi.mul_apply]; split_ifs <;> simp
  let ι : Fin 2 → Fin 4 := fun x => e2 (emb (e1.symm x))
  have hιInj : Function.Injective ι :=
    e2.injective.comp (hembInj.comp e1.symm.injective)
  have hιMap : ∀ x y : Fin 2, ι (op1 x y) = op2 (ι x) (ι y) := fun x y => by
    simp only [ι, op1, op2, transportOp_apply, Equiv.symm_apply_apply, hembMul]
  have hSumOpt : ∀ (p : PMF (Option Bool)),
      p none + p (some true) + p (some false) = 1 := fun p => by
    have h := PMF.tsum_coe p
    rw [tsum_fintype] at h
    have huniv :
        (Finset.univ : Finset (Option Bool)) = {none, some true, some false} := by decide
    rw [huniv] at h
    simpa [add_assoc] using h
  have hFalse1Pos : (0 : ENNReal) < psEval (A.run (q 2)) op1 (some false) := by
    by_contra h0
    have hz : psEval (A.run (q 2)) op1 (some false) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have ht1 : psEval (A.run (q 2)) op1 (some true) = 1 := by
      simpa [hhalt op1, hz] using hSumOpt (psEval (A.run (q 2)) op1)
    rw [psAlgoAcceptProb_eq, ht1, ENNReal.toReal_one] at hRej
    linarith
  have hc := ps_submagma_eval_le op2 op1 ι hιInj hιMap (A.run (q 2))
    (psTranscriptBounded_of_isQueryBounded (A.run_isQueryBounded (q 2)) op1) (some false)
  have hMono := psAlgo_eval_mono_some A hq op2 false
  have hRatioPos : (0 : ENNReal) <
      ((Fintype.card (Fin 2) : ENNReal) / (Fintype.card (Fin 4) : ENNReal)) ^ (q 2) := by
    simp only [Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.div_pos (by norm_num) (by norm_num)) _
  have hFalse2Pos : (0 : ENNReal) < psEval (A.run (q 4)) op2 (some false) :=
    lt_of_lt_of_le (ENNReal.mul_pos hRatioPos.ne' hFalse1Pos.ne') (hc.trans hMono)
  have hTrue2 : psEval (A.run (q 4)) op2 (some true) = 1 := by
    rw [psAlgoAcceptProb_eq] at hAcc
    have hle1 : psEval (A.run (q 4)) op2 (some true) ≤ 1 := PMF.coe_le_one _ _
    have hneTop := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [← ENNReal.ofReal_toReal hneTop, hAcc, ENNReal.ofReal_one]
  have hsum2 := hSumOpt (psEval (A.run (q 4)) op2)
  rw [hTrue2] at hsum2
  have hFalse2Zero : psEval (A.run (q 4)) op2 (some false) = 0 := by
    have hle : (1 : ENNReal) + psEval (A.run (q 4)) op2 (some false) ≤ 1 + 0 := by
      conv_rhs => rw [add_zero, ← hsum2]
      calc (1 : ENNReal) + psEval (A.run (q 4)) op2 (some false)
          = 0 + 1 + psEval (A.run (q 4)) op2 (some false) := by simp
        _ ≤ psEval (A.run (q 4)) op2 none + 1 + psEval (A.run (q 4)) op2 (some false) :=
            add_le_add (add_le_add bot_le le_rfl) le_rfl
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle)
  exact hFalse2Pos.ne' hFalse2Zero

private theorem bernoulli_sub_le_pow_nat (M q : ℕ) :
    (1 - (q : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤ (((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ q) := by
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hEq : (M : ℝ) / ((M + 1 : ℕ) : ℝ) = 1 + (-(1 / ((M + 1 : ℕ) : ℝ))) := by
    push_cast; field_simp; ring
  rw [hEq]
  have hge : (-2 : ℝ) ≤ -(1 / ((M + 1 : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos M) (le_of_lt hM1)
    linarith
  have hbern := one_add_mul_le_pow hge q
  have hr : 1 + (q : ℝ) * -(1 / ((M + 1 : ℕ) : ℝ)) = 1 - (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by ring
  linarith

/-- **Case-2 Refutation of Sublinear Unpromised PS-Model Testers (`PSTester`)**: For ANY abelian
class `𝒞`, ANY `0 < ε ≤ 1 / 7`, ANY `M ≥ 16` admitting an operation `opM` in `𝒞` on `Fin M`, and
ANY two-sided PS-model tester `T : PSTester` with query bound `q : ℕ → ℕ`, we have
`M + 1 ≤ 2 * q M` (i.e., `Ω(n)` queries are unavoidable without a group promise). Refutes literal
PS-model Intro Thms 1.1–1.2, `Theorem \ref{TestAbelianGroup}`, and Sec. 6 Thms 6.1–6.2. -/
theorem psModel_tester_omega_n {𝒞 : AbelianClass} {ε : ℝ} (_hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    {M : ℕ} (hM : 16 ≤ M) (opM : Fin M → Fin M → Fin M) (hIn : InClass 𝒞 opM)
    (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T 𝒞 ε q) :
    M + 1 ≤ 2 * q M := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨gM, hmul, _⟩ := inClass_iff.mp hIn
  have hopM : gM.mul = opM := funext fun x => funext fun y => hmul x y
  let opAbs : Fin (M + 1) → Fin (M + 1) → Fin (M + 1) := absorbingOp opM
  have hFar : IsFarFromClass 𝒞 opAbs ε := by
    have h17 := absorbingOp_far_from_class hM gM.toGroup 𝒞
    rw [show gM.toGroup.mul = opM from hopM] at h17
    rw [isFarFromClass_iff] at h17 ⊢
    intro op' hop'
    have h := isFarFromOp_iff.mp (h17 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin (M + 1)) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hAcc : 2 / 3 ≤ psAcceptProb T opM := hT.accept M opM hIn
  have hRej : psAcceptProb T opAbs ≤ 1 / 3 := hT.reject (M + 1) opAbs hFar
  let ι : Fin M → Fin (M + 1) := fun x => ⟨x.val, by omega⟩
  have hιInj : Function.Injective ι := fun x y h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  have hιMap : ∀ x y : Fin M, ι (opM x y) = opAbs (ι x) (ι y) := fun x y => by
    exact (absorbingOp_lt opM x y).symm
  have hc := ps_submagma_eval_le opAbs opM ι hιInj hιMap T (hT.queryBounded M opM) true
  simp only [Fintype.card_fin] at hc
  have hReal : (((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M)) * psAcceptProb T opM ≤
      psAcceptProb T opAbs := by
    rw [psAcceptProb_eq, psAcceptProb_eq]
    have htop : psEval T opAbs true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have h1 := ENNReal.toReal_mono htop hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h1
    exact h1
  have hPowLe : ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M) ≤ 1 / 2 := by
    have hnn : (0 : ℝ) ≤ ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M) := by positivity
    nlinarith
  have hBern := bernoulli_sub_le_pow_nat M (q M)
  have hDiv : (1 / 2 : ℝ) ≤ (q M : ℝ) / ((M + 1 : ℕ) : ℝ) := by linarith
  have hM1Pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hM1Pos] at hDiv
  have hNatR : ((M + 1 : ℕ) : ℝ) ≤ ((2 * q M : ℕ) : ℝ) := by push_cast at hDiv ⊢; linarith
  exact_mod_cast hNatR

/-- **Case-2 Refutation of Sublinear Unpromised PS-Model Testers (`PSAlgo Bool`)**: For ANY abelian
class `𝒞`, ANY `0 < ε ≤ 1 / 7`, ANY `M ≥ 16` admitting `opM` in `𝒞` on `Fin M`, and ANY unbounded
adaptive `A : PSAlgo Bool` with `IsPSAlgoTester A 𝒞 ε q` and `q M ≤ q (M + 1)`, we have
`M + 1 ≤ 2 * q M`. -/
theorem psAlgo_tester_omega_n {𝒞 : AbelianClass} {ε : ℝ} (_hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    {M : ℕ} (hM : 16 ≤ M) (opM : Fin M → Fin M → Fin M) (hIn : InClass 𝒞 opM)
    (A : PSAlgo Bool) (q : ℕ → ℕ) (hq : q M ≤ q (M + 1)) (hA : IsPSAlgoTester A 𝒞 ε q) :
    M + 1 ≤ 2 * q M := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨gM, hmul, _⟩ := inClass_iff.mp hIn
  have hopM : gM.mul = opM := funext fun x => funext fun y => hmul x y
  let opAbs : Fin (M + 1) → Fin (M + 1) → Fin (M + 1) := absorbingOp opM
  have hFar : IsFarFromClass 𝒞 opAbs ε := by
    have h17 := absorbingOp_far_from_class hM gM.toGroup 𝒞
    rw [show gM.toGroup.mul = opM from hopM] at h17
    rw [isFarFromClass_iff] at h17 ⊢
    intro op' hop'
    have h := isFarFromOp_iff.mp (h17 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin (M + 1)) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hAcc : 2 / 3 ≤ psAlgoAcceptProb A opM (q M) := hA.accept M opM hIn
  have hRej : psAlgoAcceptProb A opAbs (q (M + 1)) ≤ 1 / 3 := hA.reject (M + 1) opAbs hFar
  let ι : Fin M → Fin (M + 1) := fun x => ⟨x.val, by omega⟩
  have hιInj : Function.Injective ι := fun x y h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  have hιMap : ∀ x y : Fin M, ι (opM x y) = opAbs (ι x) (ι y) := fun x y =>
    (absorbingOp_lt opM x y).symm
  have hc := (ps_submagma_eval_le opAbs opM ι hιInj hιMap (A.run (q M))
    (psTranscriptBounded_of_isQueryBounded (A.run_isQueryBounded (q M)) opM) (some true)).trans
    (psAlgo_eval_mono_some A hq opAbs true)
  simp only [Fintype.card_fin] at hc
  have hReal : (((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M)) * psAlgoAcceptProb A opM (q M) ≤
      psAlgoAcceptProb A opAbs (q (M + 1)) := by
    rw [psAlgoAcceptProb_eq, psAlgoAcceptProb_eq]
    have htop : psEval (A.run (q (M + 1))) opAbs (some true) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have h1 := ENNReal.toReal_mono htop hc
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h1
    exact h1
  have hPowLe : ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M) ≤ 1 / 2 := by
    have hnn : (0 : ℝ) ≤ ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ (q M) := by positivity
    nlinarith
  have hBern := bernoulli_sub_le_pow_nat M (q M)
  have hDiv : (1 / 2 : ℝ) ≤ (q M : ℝ) / ((M + 1 : ℕ) : ℝ) := by linarith
  have hM1Pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hM1Pos] at hDiv
  have hNatR : ((M + 1 : ℕ) : ℝ) ≤ ((2 * q M : ℕ) : ℝ) := by push_cast at hDiv ⊢; linarith
  exact_mod_cast hNatR

private theorem exists_cyclic_inClass (M : ℕ) [NeZero M] :
    ∃ opM : Fin M → Fin M → Fin M, InClass cyclicClass opM := by
  let e : Multiplicative (ZMod M) ≃ Fin M :=
    Multiplicative.toAdd.trans (ZMod.finEquiv M).symm.toEquiv
  let gM : CommGroup (Fin M) := transportCommGroup e
  have hCycZ : IsCyclic (Multiplicative (ZMod M)) := by
    refine ⟨Multiplicative.ofAdd (1 : ZMod M), fun x => ?_⟩
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    apply Multiplicative.toAdd.injective
    simp
  have hInG : InClassGroup cyclicClass (OnGroup gM) :=
    inClassGroup_cyclicClass_iff.mpr
      (isCyclic_of_surjective (transportCommMulEquiv e).toMonoidHom
        (transportCommMulEquiv e).surjective)
  obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInG
  exact ⟨gM.mul, inClass_iff.mpr
    ⟨gM, fun _ _ => rfl, isIsoClosed_cyclicClass.of_mulEquiv H gM eH.symm hH⟩⟩

private theorem exists_vectorSpace_inClass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ op : Fin (p ^ k) → Fin (p ^ k) → Fin (p ^ k),
      InClass (vectorSpaceClass p) op ∧ InClass (pGroupClass p) op := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Fin k → Multiplicative (ZMod p)) = p ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let e : (Fin k → Multiplicative (ZMod p)) ≃ Fin (p ^ k) := Fintype.equivFinOfCardEq hcard
  let g : CommGroup (Fin (p ^ k)) := transportCommGroup e
  have hVSG : InClassGroup (vectorSpaceClass p) (OnGroup g) := by
    rw [inClassGroup_vectorSpaceClass_iff]
    intro x
    have hme := (transportCommMulEquiv e).symm
    apply hme.injective
    rw [map_pow, map_one]
    ext j
    apply Multiplicative.toAdd.injective
    simp
  have hPGG : InClassGroup (pGroupClass p) (OnGroup g) := by
    rw [inClassGroup_pGroupClass_iff]
    have hcardG : Nat.card (OnGroup g) = p ^ k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr (onGroupEquiv g), Fintype.card_fin]
    exact IsPGroup.of_card hcardG
  obtain ⟨H₁, ⟨e₁⟩, h₁⟩ := inClassGroup_iff.mp hVSG
  obtain ⟨H₂, ⟨e₂⟩, h₂⟩ := inClassGroup_iff.mp hPGG
  exact ⟨g.mul,
    inClass_iff.mpr
      ⟨g, fun _ _ => rfl, (isIsoClosed_vectorSpaceClass p).of_mulEquiv H₁ g e₁.symm h₁⟩,
    inClass_iff.mpr
      ⟨g, fun _ _ => rfl, (isIsoClosed_pGroupClass p).of_mulEquiv H₂ g e₂.symm h₂⟩⟩

/-- **Case-2 Refutation of Sublinear Unpromised PS-Model Testers (`¬ IsPSTester`)**: For ANY
abelian class `𝒞` inhabited on all sizes `M ≥ 16`, ANY `0 < ε ≤ 1 / 7`, and ANY `PSTester` with
query bound `q : ℕ → ℕ` strictly sublinear at some `M ≥ 16` (`2 * q M < M + 1`), `T` is NOT a
PS-model tester for `𝒞` at proximity `ε`. -/
theorem psModel_sublinear_tester_false {𝒞 : AbelianClass} {ε : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    (hInf : ∀ M ≥ 16, ∃ opM : Fin M → Fin M → Fin M, InClass 𝒞 opM)
    (T : PSTester) (q : ℕ → ℕ) (hSub : ∃ M ≥ 16, 2 * q M < M + 1) :
    ¬ IsPSTester T 𝒞 ε q := fun hT => by
  obtain ⟨M, hM, hlt⟩ := hSub
  obtain ⟨opM, hIn⟩ := hInf M hM
  exact absurd (psModel_tester_omega_n hε hε7 hM opM hIn T q hT) (by omega)

/-- Refutation of sublinear unpromised PS-model testing for `allAbelianClass`
(`main.tex:74-76, 329-331`): every `PSTester` with `0 < ε ≤ 1 / 7` requires `q M ≥ (M + 1) / 2`
for all `M ≥ 16`. -/
theorem psModel_tester_allAbelian_omega_n {ε : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T allAbelianClass ε q) :
    ∀ M ≥ 16, M + 1 ≤ 2 * q M := by
  intro M hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨opM, hCycM⟩ := exists_cyclic_inClass M
  obtain ⟨gM, hmul, _⟩ := inClass_iff.mp hCycM
  have hInAb : InClass allAbelianClass opM := by
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp (inClassGroup_allAbelianClass (OnGroup gM))
    exact inClass_iff.mpr ⟨gM, hmul, isIsoClosed_allAbelianClass.of_mulEquiv H gM eH.symm hH⟩
  exact psModel_tester_omega_n hε hε7 hM opM hInAb T q hT

/-- Refutation of sublinear unpromised PS-model testing for `allAbelianClass` (`PSAlgo Bool`). -/
theorem psAlgo_tester_allAbelian_omega_n {ε : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    (A : PSAlgo Bool) (q : ℕ → ℕ) (hq : Monotone q) (hA : IsPSAlgoTester A allAbelianClass ε q) :
    ∀ M ≥ 16, M + 1 ≤ 2 * q M := by
  intro M hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨opM, hCycM⟩ := exists_cyclic_inClass M
  obtain ⟨gM, hmul, _⟩ := inClass_iff.mp hCycM
  have hInAb : InClass allAbelianClass opM := by
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp (inClassGroup_allAbelianClass (OnGroup gM))
    exact inClass_iff.mpr ⟨gM, hmul, isIsoClosed_allAbelianClass.of_mulEquiv H gM eH.symm hH⟩
  exact psAlgo_tester_omega_n hε hε7 hM opM hInAb A q (hq (Nat.le_succ M)) hA

/-- Refutation of sublinear unpromised PS-model testing for `cyclicClass` (`main.tex:84`). -/
theorem psModel_tester_cyclic_omega_n {ε : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 7)
    (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T cyclicClass ε q) :
    ∀ M ≥ 16, M + 1 ≤ 2 * q M := by
  intro M hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨opM, hIn⟩ := exists_cyclic_inClass M
  exact psModel_tester_omega_n hε hε7 hM opM hIn T q hT

/-- Refutation of sublinear unpromised PS-model testing for `rankAtMostClass k` (`k ≥ 1`). -/
theorem psModel_tester_rankAtMost_omega_n {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε7 : ε ≤ 1 / 7) (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T (rankAtMostClass k) ε q) :
    ∀ M ≥ 16, M + 1 ≤ 2 * q M := by
  intro M hM
  have : NeZero M := ⟨by omega⟩
  obtain ⟨opM, hCycM⟩ := exists_cyclic_inClass M
  obtain ⟨gM, hmul, hCyc⟩ := inClass_iff.mp hCycM
  have hCycG : IsCyclic (OnGroup gM) := by
    let eF := Fintype.equivFin (OnGroup gM)
    exact inClassGroup_cyclicClass_iff.mp (inClassGroup_iff.mpr
      ⟨transportCommGroup eF, ⟨transportCommMulEquiv eF⟩,
        isIsoClosed_cyclicClass.of_mulEquiv gM (transportCommGroup eF)
          (transportCommMulEquiv eF) hCyc⟩)
  obtain ⟨gen, hgen⟩ := hCycG
  have hRankLe : groupRank (OnGroup gM) ≤ k := by
    have hcl : Subgroup.closure (({gen} : Finset (OnGroup gM)) : Set (OnGroup gM)) = ⊤ := by
      ext x
      simp only [Finset.coe_singleton, Subgroup.mem_top, iff_true, Subgroup.mem_closure_singleton]
      exact hgen x
    exact (groupRank_le_of_closure_eq_top {gen} hcl).trans (by simp [hk])
  have hInR : InClass (rankAtMostClass k) opM := by
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp ((inClassGroup_rankAtMostClass_iff k).mpr hRankLe)
    exact inClass_iff.mpr ⟨gM, hmul, (isIsoClosed_rankAtMostClass k).of_mulEquiv H gM eH.symm hH⟩
  exact psModel_tester_omega_n hε hε7 hM opM hInR T q hT

/-- Refutation of sublinear unpromised PS-model testing for `pGroupClass p` (`p` prime). -/
theorem psModel_tester_pGroup_omega_n {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε)
    (hε7 : ε ≤ 1 / 7) (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T (pGroupClass p) ε q) :
    ∀ k : ℕ, 16 ≤ p ^ k → p ^ k + 1 ≤ 2 * q (p ^ k) := by
  intro k hk
  obtain ⟨op, _, hPG⟩ := exists_vectorSpace_inClass hp k
  exact psModel_tester_omega_n hε hε7 hk op hPG T q hT

/-- Refutation of sublinear unpromised PS-model testing for `vectorSpaceClass p` (`p` prime). -/
theorem psModel_tester_vectorSpace_omega_n {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε)
    (hε7 : ε ≤ 1 / 7) (T : PSTester) (q : ℕ → ℕ) (hT : IsPSTester T (vectorSpaceClass p) ε q) :
    ∀ k : ℕ, 16 ≤ p ^ k → p ^ k + 1 ≤ 2 * q (p ^ k) := by
  intro k hk
  obtain ⟨op, hVS, _⟩ := exists_vectorSpace_inClass hp k
  exact psModel_tester_omega_n hε hε7 hk op hVS T q hT

/-- Unconditional non-vacuity witness for the PS-model Case-2 refutations: `evenRankClass` has a
certified `O(1)`-time RAM decider, and size `M = 16` (`ε = 1 / 7`) non-vacuously inhabits all five
refuted abelian classes. -/
theorem witness_psModel_refutations_nonvacuous :
    IsIsoClosed evenRankClass ∧
    IsRAMSubclassDecider evenRankClass decideEvenRankProg (fun _ => 7) ∧
    (0 : ℝ) < 1 / 7 ∧ (1 / 7 : ℝ) ≤ 1 / 7 ∧
    (∃ op : Fin 16 → Fin 16 → Fin 16, InClass cyclicClass op) ∧
    (∃ op : Fin 16 → Fin 16 → Fin 16,
      InClass (vectorSpaceClass 2) op ∧ InClass (pGroupClass 2) op) :=
  ⟨isIsoClosed_evenRankClass, evenRank_ramDecider, by norm_num, le_rfl,
    exists_cyclic_inClass 16, exists_vectorSpace_inClass Nat.prime_two 4⟩

end Papers.arxiv_2606_23162
