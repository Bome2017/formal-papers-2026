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

public import Papers.arxiv_2606_23162.LowerBoundsPSRefute
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PS-Model Lower Bounds (`Lemma \ref{IsunKnown}`, `Theorem \ref{lb04}`, and Intro Theorem 1.4)

Establishes the `Ω(√|G|)` PS-model lower bounds of `arXiv:2606.23162`:

1. **`Lemma \ref{IsunKnown}` (`main.tex:553-555`)**: By coupling against a dimension-independent
   ideal `𝔽_2`-vector-space oracle (`idealF2Handler` on `Finset ℕ` with `symmDiff`), proves any
   PS-model algorithm distinguishing `ℤ_2^{m-1}` from `ℤ_2^m` with advantage `≥ 1 / 3` satisfies
   `2 ^ m ≤ 9 * Q ^ 2` (`Q ≥ √|G| / 3 = Ω(√|G|)`), for both `PSTester` and `PSAlgo Bool`.
2. **`Theorem \ref{lb04}` and Intro Theorem 1.4 (`main.tex:97-99, 574-585`)**: Combining
   `Lemma \ref{IsunKnown}` with `QuarterFarZ2.z2Odd_vs_evenRank_quarter_far`, proves any PS-model
   tester for `evenRankClass` with `0 < ε ≤ 1 / 4` (even promised to run on abelian groups) must
   make at least `√|G| / 3 = Ω(√|G|)` queries (`theorem_lb04_ps`, `theorem_lb04_psAlgo`,
   `intro_thm_1_4`).

## Main definitions

* `F2Pow`.

## Main results

* `lemma_isunKnown_ps`, `lemma_isunKnown_psAlgo`.
* `theorem_lb04_ps`, `theorem_lb04_psAlgo`, `intro_thm_1_4`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib
open scoped symmDiff

/-! ### `Lemma \ref{IsunKnown}` and `Theorem \ref{lb04}` (`Ω(√|G|)` in PS-Model) -/

/-- Elementary abelian `2`-group `ℤ_2^d` of order `2^d`. -/
abbrev F2Pow (d : ℕ) : Type :=
  Fin d → Multiplicative (ZMod 2)

private theorem f2Pow_mul_self {d : ℕ} (x : F2Pow d) : x * x = 1 := by
  ext j
  apply Multiplicative.toAdd.injective
  simp only [Pi.mul_apply, Pi.one_apply, toAdd_mul, toAdd_one]
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h2 _

private theorem f2Pow_mul_eq_one_iff {d : ℕ} (x y : F2Pow d) : x * y = 1 ↔ x = y := by
  constructor
  · intro h
    calc x = x * (y * y) := by rw [f2Pow_mul_self, mul_one]
      _ = (x * y) * y := (mul_assoc x y y).symm
      _ = y := by rw [h, one_mul]
  · intro h; subst h; exact f2Pow_mul_self x

private def evalF2Vec {d Q : ℕ} (B : Fin Q → F2Pow d) (s : Finset ℕ) : F2Pow d :=
  ∏ k ∈ s, if h : k < Q then B ⟨k, h⟩ else 1

private theorem evalF2Vec_singleton {d Q : ℕ} (B : Fin Q → F2Pow d) {r : ℕ} (hr : r < Q) :
    evalF2Vec B {r} = B ⟨r, hr⟩ := by
  simp [evalF2Vec, hr]

private theorem evalF2Vec_symmDiff {d Q : ℕ} (B : Fin Q → F2Pow d) (u v : Finset ℕ) :
    evalF2Vec B (u ∆ v) = evalF2Vec B u * evalF2Vec B v := by
  unfold evalF2Vec
  let f : ℕ → F2Pow d := fun k => if h : k < Q then B ⟨k, h⟩ else 1
  have hu : ∏ k ∈ u, f k = (∏ k ∈ u \ v, f k) * ∏ k ∈ u ∩ v, f k := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter u v), Finset.sdiff_union_inter]
  have hv : ∏ k ∈ v, f k = (∏ k ∈ v \ u, f k) * ∏ k ∈ u ∩ v, f k := by
    rw [Finset.inter_comm u v, ← Finset.prod_union (Finset.disjoint_sdiff_inter v u),
      Finset.sdiff_union_inter]
  have hsd : ∏ k ∈ u ∆ v, f k = (∏ k ∈ u \ v, f k) * ∏ k ∈ v \ u, f k := by
    rw [symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have hsq : (∏ k ∈ u ∩ v, f k) * (∏ k ∈ u ∩ v, f k) = 1 := f2Pow_mul_self _
  rw [hsd, hu, hv]
  calc (∏ k ∈ u \ v, f k) * (∏ k ∈ v \ u, f k)
      = (∏ k ∈ u \ v, f k) * (∏ k ∈ v \ u, f k) *
          ((∏ k ∈ u ∩ v, f k) * (∏ k ∈ u ∩ v, f k)) := by rw [hsq, mul_one]
    _ = ((∏ k ∈ u \ v, f k) * (∏ k ∈ u ∩ v, f k)) *
          ((∏ k ∈ v \ u, f k) * (∏ k ∈ u ∩ v, f k)) := by ac_rfl

private theorem card_tape_collision_eq {d Q : ℕ} (u v : Finset ℕ) (hne : u ≠ v)
    (hu : ∀ k ∈ u, k < Q) (hv : ∀ k ∈ v, k < Q) :
    (Finset.univ.filter fun B : Fin Q → F2Pow d => evalF2Vec B u = evalF2Vec B v).card *
      2 ^ d = Fintype.card (Fin Q → F2Pow d) := by
  have hw_ne : (u ∆ v).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hne (symmDiff_eq_bot.mp h)
  obtain ⟨k0, hk0⟩ := hw_ne
  have hk0Q : k0 < Q := by
    rcases Finset.mem_symmDiff.mp hk0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hu k0 h
    · exact hv k0 h
  let idx0 : Fin Q := ⟨k0, hk0Q⟩
  let Rest := {j : Fin Q // j ≠ idx0}
  let split : (Fin Q → F2Pow d) ≃ F2Pow d × (Rest → F2Pow d) :=
    { toFun := fun B => (B idx0, fun j => B j.1)
      invFun := fun p j => if h : j = idx0 then p.1 else p.2 ⟨j, h⟩
      left_inv := fun B => by
        funext j; dsimp only; by_cases h : j = idx0
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, f⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [j.2] }
  have hRestProd : ∀ B : Fin Q → F2Pow d,
      evalF2Vec B u = evalF2Vec B v ↔
        B idx0 = ∏ k ∈ (u ∆ v).erase k0, if h : k < Q then B ⟨k, h⟩ else 1 := by
    intro B
    rw [← f2Pow_mul_eq_one_iff, ← evalF2Vec_symmDiff, evalF2Vec,
      ← Finset.mul_prod_erase (u ∆ v) _ hk0]
    simp only [hk0Q, ↓reduceDIte, f2Pow_mul_eq_one_iff]
    rfl
  have hBij : (Finset.univ.filter fun B : Fin Q → F2Pow d =>
      evalF2Vec B u = evalF2Vec B v).card = Fintype.card (Rest → F2Pow d) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun B _ => (split B).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro B₁ h₁ B₂ h₂ hEq
      have h1 := (hRestProd B₁).mp (Finset.mem_filter.mp h₁).2
      have h2 := (hRestProd B₂).mp (Finset.mem_filter.mp h₂).2
      have hneEq : ∀ j : Fin Q, j ≠ idx0 → B₁ j = B₂ j := fun j hj => congrFun hEq ⟨j, hj⟩
      funext j
      by_cases hj : j = idx0
      · subst hj
        rw [h1, h2]
        refine Finset.prod_congr rfl fun k hk => ?_
        split_ifs with hkQ
        · exact hneEq ⟨k, hkQ⟩ (fun heq => (Finset.mem_erase.mp hk).1 (congrArg Fin.val heq))
        · rfl
      · exact hneEq j hj
    · intro f _
      let val0 : F2Pow d :=
        ∏ k ∈ (u ∆ v).erase k0, if h : k < Q then
          if hne' : (⟨k, h⟩ : Fin Q) = idx0 then 1 else f ⟨⟨k, h⟩, hne'⟩
        else 1
      let B : Fin Q → F2Pow d := split.symm (val0, f)
      refine ⟨B, ?_, by simp [B]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hRestProd B]
      have hB0 : B idx0 = val0 := by simp [B, split]
      rw [hB0]
      refine Finset.prod_congr rfl fun k hk => ?_
      split_ifs with hkQ hne'
      · exact absurd (congrArg Fin.val hne') (Finset.mem_erase.mp hk).1
      · simp [B, split, hne']
      · rfl
  have hCardF2 : Fintype.card (F2Pow d) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hBij, Fintype.card_congr split, Fintype.card_prod, hCardF2, mul_comm]

/-- Ideal dimension-independent `𝔽_2`-vector-space PS-model handler: tracks sample counter `r` and
formal `Finset ℕ` vectors under `symmDiff`. -/
private noncomputable def idealF2Handler :
    (q : PSQuery) → StateT (ℕ × List (Finset ℕ)) PMF (psSpec q)
  | .sample => fun (r, coords) =>
      PMF.pure (coords.length, (r + 1, coords ++ [{r}]))
  | .mul i j => fun (r, coords) =>
      match coords[i]?, coords[j]? with
      | some u, some v =>
        let res := internElem (u ∆ v) coords
        PMF.pure (some res.1, (r, res.2))
      | _, _ => PMF.pure (none, (r, coords))

/-- Ideal output distribution of a PS-model program `P` against `idealF2Handler`. -/
private noncomputable def idealF2Eval {α : Type} (P : ProbOracleComp psSpec α) : PMF α :=
  (ProbOracleComp.runWith idealF2Handler P (0, [])).map Prod.fst

private def IdealOK (r : ℕ) (coords : List (Finset ℕ)) : Prop :=
  coords.Nodup ∧ ∀ c ∈ coords, ∀ k ∈ c, k < r

private theorem idealOK_sample {r : ℕ} {coords : List (Finset ℕ)} (h : IdealOK r coords) :
    IdealOK (r + 1) (coords ++ [{r}]) := by
  refine ⟨?_, ?_⟩
  · refine List.nodup_append.mpr ⟨h.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq
    have hlt := h.2 a ha r (heq ▸ Finset.mem_singleton_self r)
    omega
  · intro c hc k hk
    rcases List.mem_append.mp hc with hc' | hc'
    · have := h.2 c hc' k hk; omega
    · rw [List.mem_singleton.mp hc'] at hk
      rw [Finset.mem_singleton.mp hk]; omega

private theorem internElem_nodup_local {α : Type*} [DecidableEq α] (x : α) {l : List α}
    (hl : l.Nodup) : (internElem x l).2.Nodup := by
  simp only [internElem_eq_ite]
  split_ifs with h
  · exact hl
  · refine List.nodup_append.mpr ⟨hl, List.nodup_singleton x, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq; subst heq
    exact h (List.idxOf_lt_length_iff.mpr ha)

private theorem idealOK_mul {r : ℕ} {coords : List (Finset ℕ)} (h : IdealOK r coords)
    {u v : Finset ℕ} (hu : u ∈ coords) (hv : v ∈ coords) :
    IdealOK r (internElem (u ∆ v) coords).2 := by
  refine ⟨internElem_nodup_local _ h.1, fun c hc k hk => ?_⟩
  simp only [internElem_eq_ite] at hc
  split_ifs at hc
  · exact h.2 c hc k hk
  · rcases List.mem_append.mp hc with hc' | hc'
    · exact h.2 c hc' k hk
    · rw [List.mem_singleton.mp hc'] at hk
      rcases Finset.mem_symmDiff.mp hk with ⟨hk', _⟩ | ⟨hk', _⟩
      · exact h.2 u hu k hk'
      · exact h.2 v hv k hk'

private theorem internElem_length_le {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    (internElem x l).2.length ≤ l.length + 1 := by
  simp only [internElem_eq_ite]
  split_ifs
  · exact Nat.le_succ _
  · simp

private theorem idealF2_support_ok {α : Type} (P : ProbOracleComp psSpec α) {Q : ℕ}
    (hQ : ProbOracleComp.IsQueryBounded P Q) :
    ∀ (r : ℕ) (coords : List (Finset ℕ)), IdealOK r coords →
      ∀ (a : α) (r' : ℕ) (coords' : List (Finset ℕ)),
        (a, r', coords') ∈ (ProbOracleComp.runWith idealF2Handler P (r, coords)).support →
        IdealOK r' coords' ∧ r' ≤ r + Q ∧ coords'.length ≤ coords.length + Q := by
  induction hQ with
  | pure b n =>
    intro r coords hOK a r' coords' hm
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    exact ⟨hOK, by omega, by omega⟩
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      intro r coords hOK a r' coords' hm
      have hEq : OracleComp.query (Sum.inl m) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]
      rw [hEq, ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨i, _, hi⟩ := hm
      simpa using ih i r coords hOK a r' coords' hi
    | inr pq =>
      intro r coords hOK a r' coords' hm
      dsimp only [Sum.elim] at *
      change (a, r', coords') ∈
        (ProbOracleComp.runWith idealF2Handler (ProbOracleComp.query pq >>= cont)
          (r, coords)).support at hm
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨ans, r1, coords1⟩, h1, h2⟩ := hm
      cases pq with
      | sample =>
        dsimp only [idealF2Handler] at h1
        rw [PMF.mem_support_pure_iff] at h1
        obtain ⟨rfl, rfl, rfl⟩ : ans = coords.length ∧ r1 = r + 1 ∧ coords1 = coords ++ [{r}] := by
          simpa only [Prod.mk.injEq] using h1
        have hih := ih coords.length (r + 1) (coords ++ [{r}]) (idealOK_sample hOK)
          a r' coords' h2
        refine ⟨hih.1, by omega, ?_⟩
        simp only [List.length_append, List.length_singleton] at hih
        omega
      | mul i j =>
        dsimp only [idealF2Handler] at h1
        cases hi : coords[i]? with
        | none =>
          rw [hi] at h1; dsimp only at h1
          rw [PMF.mem_support_pure_iff] at h1
          obtain ⟨hans, hr1, hc1⟩ : ans = none ∧ r1 = r ∧ coords1 = coords := by
            simpa only [Prod.mk.injEq] using h1
          rw [hans, hr1, hc1] at h2
          have hih := ih none r coords hOK a r' coords' h2
          exact ⟨hih.1, by omega, by omega⟩
        | some u =>
          cases hj : coords[j]? with
          | none =>
            rw [hi, hj] at h1; dsimp only at h1
            rw [PMF.mem_support_pure_iff] at h1
            obtain ⟨hans, hr1, hc1⟩ : ans = none ∧ r1 = r ∧ coords1 = coords := by
              simpa only [Prod.mk.injEq] using h1
            rw [hans, hr1, hc1] at h2
            have hih := ih none r coords hOK a r' coords' h2
            exact ⟨hih.1, by omega, by omega⟩
          | some v =>
            rw [hi, hj] at h1; dsimp only at h1
            rw [PMF.mem_support_pure_iff] at h1
            obtain ⟨hans, hr1, hc1⟩ : ans = some (internElem (u ∆ v) coords).1 ∧
                r1 = r ∧ coords1 = (internElem (u ∆ v) coords).2 := by
              simpa only [Prod.mk.injEq] using h1
            rw [hans, hr1, hc1] at h2
            have hu : u ∈ coords := List.mem_of_getElem? hi
            have hv : v ∈ coords := List.mem_of_getElem? hj
            have hih := ih (some (internElem (u ∆ v) coords).1) r
              (internElem (u ∆ v) coords).2 (idealOK_mul hOK hu hv) a r' coords' h2
            have hlen := internElem_length_le (u ∆ v) coords
            exact ⟨hih.1, by omega, by omega⟩

/-- Tape-driven PS-model handler on `F2Pow d`: draws sample `#r` from fixed tape `B` while
`r < Q` (and uniformly if `r ≥ Q`). -/
private noncomputable def psTapeHandler {d Q : ℕ} (B : Fin Q → F2Pow d) :
    (q : PSQuery) → StateT (ℕ × List (F2Pow d)) PMF (psSpec q)
  | .sample => fun (r, seen) =>
      if hr : r < Q then
        let res := internElem (B ⟨r, hr⟩) seen
        PMF.pure (res.1, (r + 1, res.2))
      else
        (Probability.PMF.uniformOfFintype (F2Pow d)).map fun g =>
          let res := internElem g seen
          (res.1, (r + 1, res.2))
  | .mul i j => fun (r, seen) =>
      match seen[i]?, seen[j]? with
      | some a, some b =>
        let res := internElem (a * b) seen
        PMF.pure (some res.1, (r, res.2))
      | _, _ => PMF.pure (none, (r, seen))

private theorem uniformOfFintype_pi_succ_gen {G : Type*} [Fintype G] [Nonempty G]
    (k : ℕ) :
    (Probability.PMF.uniformOfFintype G).bind (fun x =>
      (Probability.PMF.uniformOfFintype (Fin k → G)).map (Fin.cons x)) =
    Probability.PMF.uniformOfFintype (Fin (k + 1) → G) := by
  classical
  ext f
  rw [PMF.bind_apply, tsum_fintype, Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fun, Fintype.card_fin]
  have hterm : ∀ x : G,
      (Probability.PMF.uniformOfFintype G x) *
        ((Probability.PMF.uniformOfFintype (Fin k → G)).map (Fin.cons x) f) =
      if x = f 0 then ((Fintype.card G : ENNReal) ^ (k + 1))⁻¹ else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype, Probability.PMF.uniformOfFintype_apply]
    by_cases hxf : x = f 0
    · subst hxf
      have huniq : ∀ tail : Fin k → G,
          (if f = Fin.cons (f 0) tail then
            Probability.PMF.uniformOfFintype (Fin k → G) tail else 0) =
          if tail = Fin.tail f then ((Fintype.card G : ENNReal) ^ k)⁻¹ else 0 := by
        intro tail
        have heq : f = Fin.cons (f 0) tail ↔ tail = Fin.tail f := by
          constructor
          · intro h; ext j
            exact (by simpa [Fin.tail] using (congrFun h j.succ).symm)
          · intro h; subst h; exact (Fin.cons_self_tail f).symm
        split_ifs with h1 h2 h2
        · rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
          push_cast; rfl
        · exact absurd (heq.mp h1) h2
        · exact absurd (heq.mpr h2) h1
        · rfl
      have hsum : (∑ tail : Fin k → G,
          if f = Fin.cons (f 0) tail then
            Probability.PMF.uniformOfFintype (Fin k → G) tail else 0) =
          ((Fintype.card G : ENNReal) ^ k)⁻¹ := by
        rw [Finset.sum_congr rfl fun tail _ => huniq tail,
          Finset.sum_ite_eq' Finset.univ (Fin.tail f)]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsum' : (∑ b : Fin k → G,
          @ite ENNReal (f = Fin.cons (f 0) b) (Classical.propDecidable _)
            (Probability.PMF.uniformOfFintype (Fin k → G) b) 0) =
          ((Fintype.card G : ENNReal) ^ k)⁻¹ :=
        (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans hsum
      rw [hsum']
      simp only [↓reduceIte, pow_succ',
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · have hzero : ∀ tail : Fin k → G,
          (if f = Fin.cons x tail then
            Probability.PMF.uniformOfFintype (Fin k → G) tail else 0) = 0 := by
        intro tail
        have hne : f ≠ Fin.cons x tail := fun h => hxf (by simpa using (congrFun h 0).symm)
        simp only [hne, ↓reduceIte]
      have hsum : (∑ tail : Fin k → G,
          if f = Fin.cons x tail then
            Probability.PMF.uniformOfFintype (Fin k → G) tail else 0) = 0 := by
        rw [Finset.sum_congr rfl fun tail _ => hzero tail, Finset.sum_const_zero]
      have hsum' : (∑ b : Fin k → G,
          @ite ENNReal (f = Fin.cons x b) (Classical.propDecidable _)
            (Probability.PMF.uniformOfFintype (Fin k → G) b) 0) = 0 :=
        (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans hsum
      rw [hsum', mul_zero]
      simp only [hxf, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq' Finset.univ (f 0)]
  simp only [Finset.mem_univ, ↓reduceIte]; push_cast; rfl

private theorem runWith_map_state_local {S₁ S₂ : Type}
    (h₁ : (q : PSQuery) → StateT S₁ PMF (psSpec q))
    (h₂ : (q : PSQuery) → StateT S₂ PMF (psSpec q))
    (f : S₁ → S₂)
    (hf : ∀ q s, (h₁ q s).map (fun x => (x.1, f x.2)) = h₂ q (f s))
    {α : Type} (P : ProbOracleComp psSpec α) (s : S₁) :
    (ProbOracleComp.runWith h₁ P s).map (fun x => (x.1, f x.2)) =
      ProbOracleComp.runWith h₂ P (f s) := by
  induction P using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
  | sample_bind m cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    congr 1; funext i; exact ih i s
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query,
      PMF.map_bind, ← hf q s, PMF.bind_map]
    congr 1; funext x; exact ih x.1 x.2

private theorem psTapeHandler_shift {d k : ℕ} (x : F2Pow d) (tail : Fin k → F2Pow d)
    {α : Type} (P : ProbOracleComp psSpec α) (r : ℕ) (seen : List (F2Pow d)) :
    (ProbOracleComp.runWith (psTapeHandler (Fin.cons x tail)) P (r + 1, seen)).map
        (fun z => (z.1, z.2.2)) =
      (ProbOracleComp.runWith (psTapeHandler tail) P (r, seen)).map
        (fun z => (z.1, z.2.2)) := by
  have hsim := runWith_map_state_local
    (psTapeHandler tail) (psTapeHandler (Fin.cons x tail))
    (fun st : ℕ × List (F2Pow d) => (st.1 + 1, st.2))
    (fun q ⟨r', sn⟩ => by
      cases q with
      | sample =>
        dsimp only [psTapeHandler]
        by_cases hr : r' < k
        · have hr1 : r' + 1 < k + 1 := by omega
          simp only [hr, hr1, ↓reduceDIte, PMF.map, PMF.pure_bind, Function.comp_apply]
          have hcons : (Fin.cons x tail : Fin (k + 1) → F2Pow d) ⟨r' + 1, hr1⟩ = tail ⟨r', hr⟩ :=
            Fin.cons_succ (α := fun _ => F2Pow d) x tail ⟨r', hr⟩
          rw [hcons]
        · have hr1 : ¬ (r' + 1 < k + 1) := by omega
          simp only [hr, hr1, ↓reduceDIte, PMF.map_comp]
          rfl
      | mul i j =>
        dsimp only [psTapeHandler]
        cases sn[i]? <;> [simp [PMF.map]; cases sn[j]? <;> simp [PMF.map]])
    P (r, seen)
  rw [← hsim, PMF.map_comp]; rfl

private theorem psHandler_eq_avg_tape {d : ℕ} {α : Type} (P : ProbOracleComp psSpec α)
    {Q : ℕ} (hQ : ProbOracleComp.IsQueryBounded P Q) :
    ∀ (k : ℕ), Q ≤ k → ∀ (seen : List (F2Pow d)),
      (Probability.PMF.uniformOfFintype (Fin k → F2Pow d)).bind (fun B =>
        (ProbOracleComp.runWith (psTapeHandler B) P (0, seen)).map fun z => (z.1, z.2.2)) =
      ProbOracleComp.runWith (psHandler (G := F2Pow d) (fun x y => x * y)) P seen := by
  induction hQ with
  | pure a n =>
    intro k _ seen
    simp [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      intro k hk seen
      have hEq : OracleComp.query (Sum.inl m) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]
      rw [hEq]
      simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      rw [PMF.bind_comm]
      congr 1; funext i
      exact ih i k (by simpa using hk) seen
    | inr pq =>
      intro k hk seen
      have hk1 : 1 ≤ k := by simp at hk; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hle' : n ≤ k' := by simp at hk; omega
      change (Probability.PMF.uniformOfFintype (Fin (k' + 1) → F2Pow d)).bind (fun B =>
        (ProbOracleComp.runWith (psTapeHandler B) (ProbOracleComp.query pq >>= cont)
          (0, seen)).map fun z => (z.1, z.2.2)) =
        ProbOracleComp.runWith (psHandler (G := F2Pow d) (fun x y => x * y))
          (ProbOracleComp.query pq >>= cont) seen
      cases pq with
      | sample =>
        rw [← uniformOfFintype_pi_succ_gen (G := F2Pow d) k', PMF.bind_bind,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, psHandler_sample,
          PMF.bind_map]
        congr 1; funext x
        rw [PMF.bind_map]
        have hstep : ∀ tail : Fin k' → F2Pow d,
            (ProbOracleComp.runWith (psTapeHandler (Fin.cons x tail))
              (ProbOracleComp.query PSQuery.sample >>= cont) (0, seen)).map
              (fun z => (z.1, z.2.2)) =
            (ProbOracleComp.runWith (psTapeHandler tail)
              (cont (internElem x seen).1) (0, (internElem x seen).2)).map
              (fun z => (z.1, z.2.2)) := fun tail => by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          dsimp only [psTapeHandler]
          simp only [Nat.zero_lt_succ, ↓reduceDIte, PMF.pure_bind]
          have h0 : (Fin.cons x tail : Fin (k' + 1) → F2Pow d) ⟨0, Nat.zero_lt_succ k'⟩ = x :=
            Fin.cons_zero (α := fun _ => F2Pow d) x tail
          rw [h0]
          exact psTapeHandler_shift x tail (cont (internElem x seen).1) 0 (internElem x seen).2
        have hEqB : (Probability.PMF.uniformOfFintype (Fin k' → F2Pow d)).bind (fun tail =>
              (ProbOracleComp.runWith (psTapeHandler (Fin.cons x tail))
                (ProbOracleComp.query PSQuery.sample >>= cont) (0, seen)).map
                fun z => (z.1, z.2.2)) =
            (Probability.PMF.uniformOfFintype (Fin k' → F2Pow d)).bind (fun tail =>
              (ProbOracleComp.runWith (psTapeHandler tail)
                (cont (internElem x seen).1) (0, (internElem x seen).2)).map
                fun z => (z.1, z.2.2)) := by
          congr 1; funext tail; exact hstep tail
        change (Probability.PMF.uniformOfFintype (Fin k' → F2Pow d)).bind (fun tail =>
              (ProbOracleComp.runWith (psTapeHandler (Fin.cons x tail))
                (ProbOracleComp.query PSQuery.sample >>= cont) (0, seen)).map
                fun z => (z.1, z.2.2)) = _
        rw [hEqB]
        exact ih (internElem x seen).1 k' hle' (internElem x seen).2
      | mul i j =>
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, psHandler_mul]
        cases hi : seen[i]? with
        | none =>
          simp only [PMF.pure_bind]
          have hstep : ∀ B : Fin (k' + 1) → F2Pow d,
              (ProbOracleComp.runWith (psTapeHandler B)
                (ProbOracleComp.query (PSQuery.mul i j) >>= cont) (0, seen)).map
                (fun z => (z.1, z.2.2)) =
              (ProbOracleComp.runWith (psTapeHandler B) (cont none) (0, seen)).map
                (fun z => (z.1, z.2.2)) := fun B => by
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            dsimp only [psTapeHandler]; rw [hi]; simp [PMF.pure_bind]
          simp_rw [hstep]
          exact ih none (k' + 1) (by omega) seen
        | some a =>
          cases hj : seen[j]? with
          | none =>
            simp only [PMF.pure_bind]
            have hstep : ∀ B : Fin (k' + 1) → F2Pow d,
                (ProbOracleComp.runWith (psTapeHandler B)
                  (ProbOracleComp.query (PSQuery.mul i j) >>= cont) (0, seen)).map
                  (fun z => (z.1, z.2.2)) =
                (ProbOracleComp.runWith (psTapeHandler B) (cont none) (0, seen)).map
                  (fun z => (z.1, z.2.2)) := fun B => by
              rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
              dsimp only [psTapeHandler]; rw [hi, hj]; simp [PMF.pure_bind]
            simp_rw [hstep]
            exact ih none (k' + 1) (by omega) seen
          | some b =>
            simp only [PMF.pure_bind]
            have hstep : ∀ B : Fin (k' + 1) → F2Pow d,
                (ProbOracleComp.runWith (psTapeHandler B)
                  (ProbOracleComp.query (PSQuery.mul i j) >>= cont) (0, seen)).map
                  (fun z => (z.1, z.2.2)) =
                (ProbOracleComp.runWith (psTapeHandler B)
                  (cont (some (internElem (a * b) seen).1)) (0, (internElem (a * b) seen).2)).map
                  (fun z => (z.1, z.2.2)) := fun B => by
              rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
              dsimp only [psTapeHandler]; rw [hi, hj]; simp [PMF.pure_bind]
            simp_rw [hstep]
            exact ih (some (internElem (a * b) seen).1) (k' + 1) (by omega)
              (internElem (a * b) seen).2

private def GoodTape {d Q : ℕ} (B : Fin Q → F2Pow d) (coords : List (Finset ℕ)) : Prop :=
  ∀ u ∈ coords, ∀ v ∈ coords, u ≠ v → evalF2Vec B u ≠ evalF2Vec B v

private theorem internElem_map_evalF2 {d Q : ℕ} (B : Fin Q → F2Pow d)
    (coords : List (Finset ℕ)) (w : Finset ℕ)
    (hGood : ∀ u ∈ coords, u ≠ w → evalF2Vec B u ≠ evalF2Vec B w)
    (hGoodC : GoodTape B coords) :
    internElem (evalF2Vec B w) (coords.map (evalF2Vec B)) =
      ((internElem w coords).1, (internElem w coords).2.map (evalF2Vec B)) := by
  have hidx : (coords.map (evalF2Vec B)).idxOf (evalF2Vec B w) = coords.idxOf w := by
    induction coords with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.idxOf_cons]
      have hbeq : (evalF2Vec B a == evalF2Vec B w) = (a == w) := by
        cases h : (a == w)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          exact hGood a List.mem_cons_self h
        · simp only [beq_iff_eq] at h ⊢
          exact congrArg (evalF2Vec B) h
      rw [hbeq]
      cases (a == w)
      · simp [ih (fun u hu => hGood u (List.mem_cons_of_mem a hu))
          (fun u hu v hv => hGoodC u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv))]
      · rfl
  simp only [internElem_eq_ite]
  rw [hidx, List.length_map]
  split_ifs
  · rfl
  · simp [List.map_append]

private theorem idealF2_prefix_monotone {α : Type} (P : ProbOracleComp psSpec α) :
    ∀ (r : ℕ) (coords : List (Finset ℕ)) (a : α) (r' : ℕ) (coords' : List (Finset ℕ)),
      (a, r', coords') ∈ (ProbOracleComp.runWith idealF2Handler P (r, coords)).support →
      r ≤ r' ∧ ∀ u ∈ coords, u ∈ coords' := by
  induction P using ProbOracleComp.induction with
  | pure b =>
    intro r coords a r' coords' hm
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    exact ⟨le_rfl, fun _ hu => hu⟩
  | sample_bind m cont ih =>
    intro r coords a r' coords' hm
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact ih i r coords a r' coords' hi
  | query_bind pq cont ih =>
    intro r coords a r' coords' hm
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨ans, r1, coords1⟩, h1, h2⟩ := hm
    have hih := ih ans r1 coords1 a r' coords' h2
    cases pq with
    | sample =>
      dsimp only [idealF2Handler] at h1
      rw [PMF.mem_support_pure_iff] at h1
      obtain ⟨rfl, hst⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
      exact ⟨by omega, fun u hu => hih.2 u (List.mem_append_left _ hu)⟩
    | mul i j =>
      dsimp only [idealF2Handler] at h1
      cases hi : coords[i]? with
      | none =>
        rw [hi] at h1; dsimp only at h1; rw [PMF.mem_support_pure_iff] at h1
        obtain ⟨rfl, hst⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        exact hih
      | some u =>
        cases hj : coords[j]? with
        | none =>
          rw [hi, hj] at h1; dsimp only at h1; rw [PMF.mem_support_pure_iff] at h1
          obtain ⟨rfl, hst⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
          exact hih
        | some v =>
          rw [hi, hj] at h1; dsimp only at h1; rw [PMF.mem_support_pure_iff] at h1
          obtain ⟨rfl, hst⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
          refine ⟨hih.1, fun w hw => hih.2 w ?_⟩
          simp only [internElem_eq_ite]; split_ifs
          · exact hw
          · exact List.mem_append_left _ hw

private theorem idealF2_good_le_tape {d Q : ℕ} (B : Fin Q → F2Pow d)
    {α : Type} (S : Set α) (P : ProbOracleComp psSpec α) :
    ∀ (r : ℕ) (coords : List (Finset ℕ)), IdealOK r coords →
      (ProbOracleComp.runWith idealF2Handler P (r, coords)).toOuterMeasure
        {x | x.1 ∈ S ∧ x.2.1 ≤ Q ∧ GoodTape B x.2.2} ≤
      ((ProbOracleComp.runWith (psTapeHandler B) P (r, coords.map (evalF2Vec B))).map
        Prod.fst).toOuterMeasure S := by
  induction P using ProbOracleComp.induction with
  | pure b =>
    intro r coords _
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
    by_cases hb : b ∈ S
    · simp only [Set.mem_ofPred_eq, hb, true_and, ↓reduceIte]
      split_ifs <;> simp
    · simp only [Set.mem_ofPred_eq, hb, false_and, ↓reduceIte]; exact bot_le
  | sample_bind m cont ih =>
    intro r coords hOK
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    have hBind : ∀ {γ δ : Type} (p : PMF γ) (f : γ → PMF δ) (E : Set δ),
        (p.bind f).toOuterMeasure E = ∑' x, p x * (f x).toOuterMeasure E := by
      intro γ δ p f E
      rw [PMF.toOuterMeasure_apply]
      have h1 : ∀ y, E.indicator (p.bind f) y = ∑' x, p x * E.indicator (f x) y := fun y => by
        by_cases hy : y ∈ E
        · simp only [Set.indicator_of_mem hy, PMF.bind_apply]
        · simp [Set.indicator_of_notMem hy]
      simp_rw [h1]; rw [tsum_comm]
      refine tsum_congr fun x => by rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    rw [hBind, hBind]
    refine tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i r coords hOK) bot_le
  | query_bind pq cont ih =>
    intro r coords hOK
    by_cases hex : ∃ x ∈ (ProbOracleComp.runWith idealF2Handler
        (ProbOracleComp.query pq >>= cont) (r, coords)).support,
        x.1 ∈ S ∧ x.2.1 ≤ Q ∧ GoodTape B x.2.2
    · obtain ⟨⟨a, r', coords'⟩, hmem, _, hr', hGood⟩ := hex
      dsimp only at hr' hGood
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
      cases pq with
      | sample =>
        dsimp only [idealF2Handler] at hmem ⊢
        rw [PMF.pure_bind] at hmem ⊢
        have hpref := idealF2_prefix_monotone (cont coords.length) (r + 1) (coords ++ [{r}])
          a r' coords' hmem
        have hrQ : r < Q := by omega
        have hrMem : ({r} : Finset ℕ) ∈ coords' :=
          hpref.2 {r} (List.mem_append_right _ (List.mem_singleton_self _))
        have hGoodNew : ∀ u ∈ coords, u ≠ {r} → evalF2Vec B u ≠ evalF2Vec B {r} := fun u hu hne =>
          hGood u (hpref.2 u (List.mem_append_left _ hu)) {r} hrMem hne
        have hGoodC : GoodTape B coords := fun u hu v hv hne =>
          hGood u (hpref.2 u (List.mem_append_left _ hu))
            v (hpref.2 v (List.mem_append_left _ hv)) hne
        have hNotMem : ({r} : Finset ℕ) ∉ coords := fun hm => by
          have := hOK.2 {r} hm r (Finset.mem_singleton_self r); omega
        have hInternEq : internElem (B ⟨r, hrQ⟩) (coords.map (evalF2Vec B)) =
            (coords.length, (coords ++ [{r}]).map (evalF2Vec B)) := by
          rw [← evalF2Vec_singleton B hrQ, internElem_map_evalF2 B coords {r} hGoodNew hGoodC]
          simp only [internElem_eq_ite]
          have hidx : ¬ coords.idxOf ({r} : Finset ℕ) < coords.length := by
            rw [List.idxOf_lt_length_iff]; exact hNotMem
          simp [hidx]
        dsimp only [psTapeHandler]
        simp only [hrQ, ↓reduceDIte, PMF.pure_bind, hInternEq]
        exact ih coords.length (r + 1) (coords ++ [{r}]) (idealOK_sample hOK)
      | mul i j =>
        dsimp only [idealF2Handler, psTapeHandler] at hmem ⊢
        rw [List.getElem?_map]
        cases hi : coords[i]? with
        | none =>
          rw [hi] at hmem; dsimp only at hmem ⊢
          simp only [Option.map_none, PMF.pure_bind] at hmem ⊢
          exact ih none r coords hOK
        | some u =>
          rw [List.getElem?_map]
          cases hj : coords[j]? with
          | none =>
            rw [hi, hj] at hmem; dsimp only at hmem ⊢
            simp only [Option.map_some, Option.map_none, PMF.pure_bind] at hmem ⊢
            exact ih none r coords hOK
          | some v =>
            rw [hi, hj] at hmem; dsimp only at hmem ⊢
            simp only [Option.map_some, PMF.pure_bind] at hmem ⊢
            have hpref := idealF2_prefix_monotone
              (cont (some (internElem (u ∆ v) coords).1)) r (internElem (u ∆ v) coords).2
              a r' coords' hmem
            have hMemIn : u ∆ v ∈ (internElem (u ∆ v) coords).2 := by
              simp only [internElem_eq_ite]; split_ifs with h
              · exact List.idxOf_lt_length_iff.mp h
              · exact List.mem_append_right _ (List.mem_singleton_self _)
            have hMemC : ∀ w ∈ coords, w ∈ coords' := fun w hw => by
              refine hpref.2 w ?_
              simp only [internElem_eq_ite]; split_ifs
              · exact hw
              · exact List.mem_append_left _ hw
            have hGoodW : ∀ w ∈ coords, w ≠ u ∆ v → evalF2Vec B w ≠ evalF2Vec B (u ∆ v) :=
              fun w hw hne => hGood w (hMemC w hw) (u ∆ v) (hpref.2 _ hMemIn) hne
            have hGoodC : GoodTape B coords := fun x hx y hy hne =>
              hGood x (hMemC x hx) y (hMemC y hy) hne
            rw [← evalF2Vec_symmDiff B u v,
              internElem_map_evalF2 B coords (u ∆ v) hGoodW hGoodC]
            exact ih (some (internElem (u ∆ v) coords).1) r (internElem (u ∆ v) coords).2
              (idealOK_mul hOK (List.mem_of_getElem? hi) (List.mem_of_getElem? hj))
    · push Not at hex
      rw [PMF.toOuterMeasure_apply]
      have hzero : ∀ x,
          ({y : α × ℕ × List (Finset ℕ) | y.1 ∈ S ∧ y.2.1 ≤ Q ∧ GoodTape B y.2.2}).indicator
            (ProbOracleComp.runWith idealF2Handler (ProbOracleComp.query pq >>= cont)
              (r, coords)) x = 0 := fun x => by
        by_cases hm : x ∈ (ProbOracleComp.runWith idealF2Handler
            (ProbOracleComp.query pq >>= cont) (r, coords)).support
        · refine Set.indicator_of_notMem (fun hx => ?_) _
          exact hex x hm hx.1 hx.2.1 hx.2.2
        · rw [PMF.mem_support_iff, not_not] at hm
          by_cases hx : x ∈ {y : α × ℕ × List (Finset ℕ) |
              y.1 ∈ S ∧ y.2.1 ≤ Q ∧ GoodTape B y.2.2}
          · rw [Set.indicator_of_mem hx, hm]
          · exact Set.indicator_of_notMem hx _
      rw [tsum_congr hzero, tsum_zero]; exact bot_le

private theorem prob_badTape_le {d Q : ℕ} (coords : List (Finset ℕ))
    (hLen : coords.length ≤ Q) (hSupp : ∀ u ∈ coords, ∀ k ∈ u, k < Q) :
    (Probability.PMF.uniformOfFintype (Fin Q → F2Pow d)).toOuterMeasure
      {B | ¬ GoodTape B coords} ≤ ((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d) := by
  classical
  set U := (Finset.univ : Finset (Fin Q → F2Pow d))
  have hBadSub : (U.filter fun B => ¬ GoodTape B coords) ⊆
      (Finset.range coords.length ×ˢ Finset.range coords.length).biUnion fun p =>
        if hp : p.1 < p.2 ∧ p.1 < coords.length ∧ p.2 < coords.length then
          if coords[p.1]'(hp.2.1) ≠ coords[p.2]'(hp.2.2) then
            U.filter fun B =>
              evalF2Vec B (coords[p.1]'(hp.2.1)) = evalF2Vec B (coords[p.2]'(hp.2.2))
          else ∅
        else ∅ := by
    intro B hB
    have hnot : ¬ GoodTape B coords := (Finset.mem_filter.mp hB).2
    unfold GoodTape at hnot; push Not at hnot
    obtain ⟨u, hu, v, hv, huv, heq⟩ := hnot
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hij : i ≠ j := fun h => huv (by subst h; rfl)
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, ?_⟩
      simp only [hlt, hi, hj, and_self, ↓reduceDIte]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      · exact absurd huv hc
    · refine ⟨(j, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, ?_⟩
      simp only [hgt, hi, hj, and_self, ↓reduceDIte]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      · exact absurd (Ne.symm huv) hc
  have hCardMul : (U.filter fun B => ¬ GoodTape B coords).card * 2 ^ d ≤
      Q ^ 2 * Fintype.card (Fin Q → F2Pow d) := by
    have h1 : (U.filter fun B => ¬ GoodTape B coords).card ≤
        ∑ p ∈ Finset.range coords.length ×ˢ Finset.range coords.length,
          (if hp : p.1 < p.2 ∧ p.1 < coords.length ∧ p.2 < coords.length then
            if coords[p.1]'(hp.2.1) ≠ coords[p.2]'(hp.2.2) then
              (U.filter fun B =>
                evalF2Vec B (coords[p.1]'(hp.2.1)) = evalF2Vec B (coords[p.2]'(hp.2.2))).card
            else 0
          else 0) := by
      refine (Finset.card_le_card hBadSub).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs <;> simp
    have h2 := Nat.mul_le_mul_right (2 ^ d) h1
    rw [Finset.sum_mul] at h2
    refine h2.trans ?_
    calc ∑ p ∈ Finset.range coords.length ×ˢ Finset.range coords.length,
          (if hp : p.1 < p.2 ∧ p.1 < coords.length ∧ p.2 < coords.length then
            if coords[p.1]'(hp.2.1) ≠ coords[p.2]'(hp.2.2) then
              (U.filter fun B =>
                evalF2Vec B (coords[p.1]'(hp.2.1)) = evalF2Vec B (coords[p.2]'(hp.2.2))).card
            else 0
          else 0) * 2 ^ d
        ≤ ∑ _p ∈ Finset.range coords.length ×ˢ Finset.range coords.length,
            Fintype.card (Fin Q → F2Pow d) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp hne
          · exact le_of_eq (card_tape_collision_eq _ _ hne
              (hSupp _ (List.getElem_mem hp.2.1)) (hSupp _ (List.getElem_mem hp.2.2)))
          · simp
          · simp
      _ = (coords.length * coords.length) * Fintype.card (Fin Q → F2Pow d) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ Q ^ 2 * Fintype.card (Fin Q → F2Pow d) := by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hLen hLen)
  rw [PMF.toOuterMeasure_apply_fintype]
  have hSum : (∑ B : Fin Q → F2Pow d,
      ({B : Fin Q → F2Pow d | ¬ GoodTape B coords}).indicator
        (Probability.PMF.uniformOfFintype (Fin Q → F2Pow d)) B) =
      ((U.filter fun B => ¬ GoodTape B coords).card : ENNReal) /
        (Fintype.card (Fin Q → F2Pow d) : ENNReal) := by
    have hEq : ∀ B : Fin Q → F2Pow d,
        ({B : Fin Q → F2Pow d | ¬ GoodTape B coords}).indicator
          (Probability.PMF.uniformOfFintype (Fin Q → F2Pow d)) B =
        if ¬ GoodTape B coords then (Fintype.card (Fin Q → F2Pow d) : ENNReal)⁻¹ else 0 := by
      intro B
      by_cases h : GoodTape B coords
      · simp [Set.indicator_of_notMem, h]
      · rw [Set.indicator_of_mem h, Probability.PMF.uniformOfFintype_apply]
        simp [h]
    rw [Finset.sum_congr rfl fun B _ => hEq B, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hSum]
  have hCpos : (Fintype.card (Fin Q → F2Pow d) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hCtop : (Fintype.card (Fin Q → F2Pow d) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2pos : ((2 : ENNReal) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have h2top : ((2 : ENNReal) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hCpos) (Or.inl hCtop),
    ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl h2pos) (Or.inl h2top)]
  exact_mod_cast hCardMul

private theorem pmf_toOuterMeasure_add_compl {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have h : ∀ x : α, S.indicator p x + Sᶜ.indicator p x = p x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [tsum_congr h, PMF.tsum_coe]

private theorem idealF2Eval_measure_le {d Q : ℕ} {α : Type}
    (P : ProbOracleComp psSpec α) (hQ : ProbOracleComp.IsQueryBounded P Q) (S : Set α) :
    (idealF2Eval P).toOuterMeasure S ≤
      (psEval P (fun x y : F2Pow d => x * y)).toOuterMeasure S +
        ((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d) := by
  classical
  set μId := ProbOracleComp.runWith idealF2Handler P (0, [])
  set μU := Probability.PMF.uniformOfFintype (Fin Q → F2Pow d)
  have hIdealMeas : (idealF2Eval P).toOuterMeasure S =
      ∑' x : α × ℕ × List (Finset ℕ),
        if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0 := by
    rw [idealF2Eval, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hm : x ∈ μId.support
    · have hOK := idealF2_support_ok P hQ 0 [] ⟨List.nodup_nil, fun _ h => nomatch h⟩
        x.1 x.2.1 x.2.2 hm
      have hle : x.2.1 ≤ Q := by simpa using hOK.2.1
      by_cases hS : x.1 ∈ S
      · rw [Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' S from hS)]
        split_ifs with hc
        · rfl
        · exact absurd ⟨hS, hle⟩ hc
      · rw [Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' S from hS)]
        simp [hS]
    · rw [PMF.mem_support_iff, not_not] at hm
      by_cases hS : x.1 ∈ S
      · rw [Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' S from hS)]
        change μId x = _
        simp [hm]
      · rw [Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' S from hS)]
        simp [hS]
  have hSplit : (idealF2Eval P).toOuterMeasure S ≤
      (∑' x : α × ℕ × List (Finset ℕ),
        (if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0) * μU.toOuterMeasure {B | GoodTape B x.2.2}) +
      (∑' x : α × ℕ × List (Finset ℕ),
        (if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0) *
          μU.toOuterMeasure {B | ¬ GoodTape B x.2.2}) := by
    rw [hIdealMeas, ← tsum_add]
    refine le_of_eq (tsum_congr fun x => ?_)
    have hCompl : μU.toOuterMeasure {B | GoodTape B x.2.2} +
        μU.toOuterMeasure {B | ¬ GoodTape B x.2.2} = 1 :=
      pmf_toOuterMeasure_add_compl μU {B | GoodTape B x.2.2}
    rw [← mul_add, hCompl, mul_one]
  refine hSplit.trans (add_le_add ?_ ?_)
  · have hPS : (psEval P (fun x y : F2Pow d => x * y)).toOuterMeasure S =
        ∑ B : Fin Q → F2Pow d, (Fintype.card (Fin Q → F2Pow d) : ENNReal)⁻¹ *
          ((ProbOracleComp.runWith (psTapeHandler B) P (0, [])).map Prod.fst).toOuterMeasure S := by
      rw [psEval_eq, ← psHandler_eq_avg_tape P hQ Q le_rfl [], PMF.map_bind,
        PMF.toOuterMeasure_apply]
      have h1 : ∀ a, S.indicator (μU.bind fun B =>
          (ProbOracleComp.runWith (psTapeHandler B) P (0, [])).map Prod.fst) a =
          ∑' B : Fin Q → F2Pow d, μU B *
            S.indicator ((ProbOracleComp.runWith (psTapeHandler B) P (0, [])).map Prod.fst) a := by
        intro a
        by_cases ha : a ∈ S
        · simp only [Set.indicator_of_mem ha, PMF.bind_apply]
        · simp [Set.indicator_of_notMem ha]
      have hEqBind : (μU.bind fun B =>
          ((ProbOracleComp.runWith (psTapeHandler B) P (0, [])).map fun z => (z.1, z.2.2)).map
            Prod.fst) =
          μU.bind fun B => (ProbOracleComp.runWith (psTapeHandler B) P (0, [])).map Prod.fst := by
        congr 1; funext B; rw [PMF.map_comp]; rfl
      rw [hEqBind]
      simp_rw [h1]; rw [tsum_comm, tsum_fintype]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [ENNReal.tsum_mul_left, Probability.PMF.uniformOfFintype_apply, PMF.toOuterMeasure_apply]
    have hSwap : (∑' x : α × ℕ × List (Finset ℕ),
        (if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0) * μU.toOuterMeasure {B | GoodTape B x.2.2}) =
        ∑ B : Fin Q → F2Pow d, (Fintype.card (Fin Q → F2Pow d) : ENNReal)⁻¹ *
          μId.toOuterMeasure {x | x.1 ∈ S ∧ x.2.1 ≤ Q ∧ GoodTape B x.2.2} := by
      have hTerm : ∀ x : α × ℕ × List (Finset ℕ),
          (if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0) * μU.toOuterMeasure {B | GoodTape B x.2.2} =
          ∑' B : Fin Q → F2Pow d, (Fintype.card (Fin Q → F2Pow d) : ENNReal)⁻¹ *
            ({y : α × ℕ × List (Finset ℕ) | y.1 ∈ S ∧ y.2.1 ≤ Q ∧ GoodTape B y.2.2}).indicator
              μId x := by
        intro x
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun B => ?_
        let E : Set (α × ℕ × List (Finset ℕ)) := {y | y.1 ∈ S ∧ y.2.1 ≤ Q ∧ GoodTape B y.2.2}
        change _ = (Fintype.card (Fin Q → F2Pow d) : ENNReal)⁻¹ * E.indicator μId x
        by_cases hG : GoodTape B x.2.2
        · rw [Set.indicator_of_mem (show B ∈ {B' | GoodTape B' x.2.2} from hG),
            Probability.PMF.uniformOfFintype_apply]
          by_cases hS : x.1 ∈ S ∧ x.2.1 ≤ Q
          · rw [Set.indicator_of_mem (show x ∈ E from ⟨hS.1, hS.2, hG⟩)]
            simp [hS, mul_comm]
          · rw [Set.indicator_of_notMem (show x ∉ E from fun h => hS ⟨h.1, h.2.1⟩)]
            simp [hS]
        · rw [Set.indicator_of_notMem (show B ∉ {B' | GoodTape B' x.2.2} from hG),
            Set.indicator_of_notMem (show x ∉ E from fun h => hG h.2.2), mul_zero, mul_zero]
      rw [tsum_congr hTerm, tsum_comm, tsum_fintype]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    rw [hSwap, hPS]
    refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ bot_le
    exact idealF2_good_le_tape B S P 0 [] ⟨List.nodup_nil, fun _ h => nomatch h⟩
  · calc ∑' x : α × ℕ × List (Finset ℕ),
          (if x.1 ∈ S ∧ x.2.1 ≤ Q then μId x else 0) *
            μU.toOuterMeasure {B | ¬ GoodTape B x.2.2}
        ≤ ∑' x : α × ℕ × List (Finset ℕ),
            μId x * (((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d)) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hm : x ∈ μId.support
          · have hOK := idealF2_support_ok P hQ 0 [] ⟨List.nodup_nil, fun _ h => nomatch h⟩
              x.1 x.2.1 x.2.2 hm
            have hSupp : ∀ u ∈ x.2.2, ∀ k ∈ u, k < Q := fun u hu k hk =>
              lt_of_lt_of_le (hOK.1.2 u hu k hk) (by simpa using hOK.2.1)
            have hBad := prob_badTape_le (d := d) x.2.2 (by simpa using hOK.2.2) hSupp
            split_ifs
            · exact mul_le_mul_of_nonneg_left hBad bot_le
            · rw [zero_mul]; exact bot_le
          · rw [PMF.mem_support_iff, not_not] at hm
            simp [hm]
      _ = (∑' x, μId x) * (((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d)) := ENNReal.tsum_mul_right
      _ = ((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d) := by rw [PMF.tsum_coe, one_mul]

/-- Distance bound between `psEval P (F2Pow d) a` and the dimension-independent `idealF2Eval P a`
for any `Q`-query-bounded PS-model program `P`. -/
private theorem psEval_f2Pow_dist_ideal_le {d Q : ℕ} {α : Type}
    (P : ProbOracleComp psSpec α) (hQ : ProbOracleComp.IsQueryBounded P Q) (a : α) :
    |(psEval P (fun x y : F2Pow d => x * y) a).toReal - (idealF2Eval P a).toReal| ≤
      ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ d) := by
  classical
  have h1 := idealF2Eval_measure_le (d := d) P hQ {a}
  have h2 := idealF2Eval_measure_le (d := d) P hQ ({a}ᶜ)
  have hMeasSingle : ∀ (p : PMF α), p.toOuterMeasure {a} = p a := fun p => by
    rw [PMF.toOuterMeasure_apply]
    have hfn : ∀ x, ({a} : Set α).indicator p x = if x = a then p x else 0 := fun x => by
      by_cases hx : x = a
      · subst hx; simp
      · simp [Set.indicator_of_notMem, hx]
    rw [tsum_congr hfn, tsum_ite_eq]
  rw [hMeasSingle, hMeasSingle] at h1
  have hTopErr : ((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top Q)) (pow_ne_zero d (by norm_num))
  have hErrR : (((Q : ENNReal) ^ 2) / ((2 : ENNReal) ^ d)).toReal =
      ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ d) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_pow]
    norm_num
  have hTopPS : psEval P (fun x y : F2Pow d => x * y) a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hTopId : idealF2Eval P a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hLow : (idealF2Eval P a).toReal ≤
      (psEval P (fun x y : F2Pow d => x * y) a).toReal + ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ d) := by
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTopPS, hTopErr⟩) h1
    rwa [ENNReal.toReal_add hTopPS hTopErr, hErrR] at hR
  have hComplId := pmf_toOuterMeasure_add_compl (idealF2Eval P) {a}
  have hComplPS := pmf_toOuterMeasure_add_compl
    (psEval P (fun x y : F2Pow d => x * y)) {a}
  rw [hMeasSingle] at hComplId hComplPS
  have hTopCId : (idealF2Eval P).toOuterMeasure ({a}ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hComplId]; exact le_add_self)
  have hTopCPS : (psEval P (fun x y : F2Pow d => x * y)).toOuterMeasure ({a}ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hComplPS]; exact le_add_self)
  have hCIdR : (idealF2Eval P a).toReal + ((idealF2Eval P).toOuterMeasure ({a}ᶜ)).toReal = 1 := by
    have h := congrArg ENNReal.toReal hComplId
    rwa [ENNReal.toReal_add hTopId hTopCId, ENNReal.toReal_one] at h
  have hCPSR : (psEval P (fun x y : F2Pow d => x * y) a).toReal +
      ((psEval P (fun x y : F2Pow d => x * y)).toOuterMeasure ({a}ᶜ)).toReal = 1 := by
    have h := congrArg ENNReal.toReal hComplPS
    rwa [ENNReal.toReal_add hTopPS hTopCPS, ENNReal.toReal_one] at h
  have hCompLe := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTopCPS, hTopErr⟩) h2
  rw [ENNReal.toReal_add hTopCPS hTopErr, hErrR] at hCompLe
  rw [abs_le]
  constructor <;> linarith

/-- Truncate any `ProbOracleComp psSpec α` to at most `k` external PS-model queries, returning
`none` if the query budget is exceeded. -/
private def truncatePS {α : Type} :
    ℕ → ProbOracleComp psSpec α → ProbOracleComp psSpec (Option α)
  | _, .pure a => pure (some a)
  | k, .liftBind (Sum.inl m) cont =>
    ProbOracleComp.sample (ProbComp.unifFin m) >>= fun i => truncatePS k (cont i)
  | 0, .liftBind (Sum.inr _) _ => pure none
  | k + 1, .liftBind (Sum.inr q) cont =>
    ProbOracleComp.query q >>= fun ans => truncatePS k (cont ans)

private theorem truncatePS_isQueryBounded {α : Type} (k : ℕ) (P : ProbOracleComp psSpec α) :
    ProbOracleComp.IsQueryBounded (truncatePS k P) k := by
  induction P generalizing k with
  | pure a => exact OracleComp.IsCostBounded.pure (some a) k
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      dsimp only [truncatePS]
      have h := (ProbOracleComp.IsQueryBounded.sample (spec := psSpec) (ProbComp.unifFin m)).bind
        (m := k) fun i => ih i k
      simpa only [zero_add] using h
    | inr pq =>
      cases k with
      | zero => exact OracleComp.IsCostBounded.pure none 0
      | succ k' =>
        dsimp only [truncatePS]
        have h := (ProbOracleComp.IsQueryBounded.query (spec := psSpec) pq).bind
          (m := k') fun ans => ih ans k'
        exact h.mono (by omega)

private theorem runWith_truncatePS_le {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) {α : Type} (k : ℕ) (P : ProbOracleComp psSpec α)
    (seen : List G) (a : α) (seen' : List G) :
    ProbOracleComp.runWith (psHandler op) (truncatePS k P) seen (some a, seen') ≤
      ProbOracleComp.runWith (psHandler op) P seen (a, seen') := by
  induction P generalizing k seen with
  | pure b =>
    simp only [truncatePS, ProbOracleComp.runWith_pure, PMF.pure_apply, Prod.mk.injEq,
      Option.some.injEq]
    by_cases h : a = b ∧ seen' = seen <;> simp [h]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      dsimp only [truncatePS]
      have hEq : PFunctor.FreeM.liftBind (Sum.inl m) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]; rfl
      rw [hEq, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
        PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i k seen) bot_le
    | inr pq =>
      cases k with
      | zero =>
        simp [truncatePS, ProbOracleComp.runWith_pure, PMF.pure_apply]
      | succ k' =>
        dsimp only [truncatePS]
        have hEq : PFunctor.FreeM.liftBind (Sum.inr pq) cont =
            ProbOracleComp.query pq >>= cont := rfl
        rw [hEq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (ih x.1 k' x.2) bot_le

private theorem runWith_truncatePS_eq_of_bounded {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) {α : Type} (k : ℕ) (P : ProbOracleComp psSpec α) (seen : List G)
    (hB : ∀ (a : α) (s' : List G) (tr : OracleComp.Transcript psSpec),
      (a, s', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op)) P
        (seen, [])).support → tr.length ≤ k) :
    ProbOracleComp.runWith (psHandler op) (truncatePS k P) seen =
      (ProbOracleComp.runWith (psHandler op) P seen).map fun x => (some x.1, x.2) := by
  induction P generalizing k seen with
  | pure b =>
    simp [truncatePS, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      dsimp only [truncatePS]
      have hEq : PFunctor.FreeM.liftBind (Sum.inl m) cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]; rfl
      rw [hEq, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      congr 1; funext i
      refine ih i k seen fun a s' tr hm => hB a s' tr ?_
      rw [hEq, ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff]
      exact ⟨i, by simp [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply], hm⟩
    | inr pq =>
      have hEq : PFunctor.FreeM.liftBind (Sum.inr pq) cont =
          ProbOracleComp.query pq >>= cont := rfl
      cases k with
      | zero =>
        exfalso
        have hSup : (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op))
            (ProbOracleComp.query pq >>= cont) (seen, [])).support.Nonempty :=
          PMF.support_nonempty _
        obtain ⟨⟨a, s', tr⟩, hm⟩ := hSup
        have hlen := hB a s' tr (hEq.symm ▸ hm)
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          PMF.mem_support_bind_iff] at hm
        obtain ⟨⟨ans, s1, t1⟩, h1, h2⟩ := hm
        rw [OracleComp.withTranscript, PMF.mem_support_map_iff] at h1
        obtain ⟨⟨ans', s1'⟩, _, hEq1⟩ := h1
        simp only [Prod.mk.injEq] at hEq1
        obtain ⟨rfl, rfl, rfl⟩ := hEq1
        rw [ProbOracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff] at h2
        obtain ⟨⟨a2, s2, fresh⟩, _, hEq2⟩ := h2
        simp only [Prod.mk.injEq] at hEq2
        obtain ⟨_, _, rfl⟩ := hEq2
        simp at hlen
      | succ k' =>
        dsimp only [truncatePS]
        rw [hEq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, PMF.map_bind]
        ext y
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun ⟨ans, s1⟩ => ?_
        by_cases hstep : (ans, s1) ∈ (psHandler op pq seen).support
        · congr 1
          have hSub := ih ans k' s1 fun a s' tr hm => by
            have hmem : (a, s', tr ++ [⟨pq, ans⟩]) ∈
                (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler op))
                  (PFunctor.FreeM.liftBind (Sum.inr pq) cont) (seen, [])).support := by
              rw [hEq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
                PMF.mem_support_bind_iff]
              refine ⟨(ans, s1, [⟨pq, ans⟩]), ?_, ?_⟩
              · rw [OracleComp.withTranscript, PMF.mem_support_map_iff]
                exact ⟨(ans, s1), hstep, rfl⟩
              · rw [ProbOracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff]
                exact ⟨(a, s', tr), hm, rfl⟩
            have hlen := hB a s' (tr ++ [⟨pq, ans⟩]) hmem
            simp at hlen; omega
          exact congrFun (congrArg DFunLike.coe hSub) y
        · rw [PMF.mem_support_iff, not_not] at hstep
          simp [hstep]

/-- **`Lemma \ref{IsunKnown}` (`main.tex:553-555`) for `PSTester`**: Any PS-model program `T`
making at most `Q` queries on `ℤ_2^m` (`m ≥ 2`) whose acceptance probabilities on `ℤ_2^m` and
`ℤ_2^{m-1}` differ by at least `1 / 3` satisfies `2 ^ m ≤ 9 * Q ^ 2` (`Q ≥ √|G| / 3 = Ω(√|G|)`).
-/
theorem lemma_isunKnown_ps {m : ℕ} (hm : 2 ≤ m) (T : PSTester) {Q : ℕ}
    (hQ : PSTranscriptBounded T (fun x y : F2Pow m => x * y) Q)
    (hSep : 1 / 3 ≤ |psAcceptProb T (fun x y : F2Pow m => x * y) -
      psAcceptProb T (fun x y : F2Pow (m - 1) => x * y)|) :
    2 ^ m ≤ 9 * Q ^ 2 := by
  let T' : ProbOracleComp psSpec (Option Bool) := truncatePS Q T
  have hQ' : ProbOracleComp.IsQueryBounded T' Q := truncatePS_isQueryBounded Q T
  have hEqM : ∀ b : Bool, psEval T' (fun x y : F2Pow m => x * y) (some b) =
      psEval T (fun x y : F2Pow m => x * y) b := fun b => by
    rw [psEval_eq, psEval_eq, runWith_truncatePS_eq_of_bounded _ Q T [] hQ, PMF.map_comp]
    have hcomp : (Prod.fst ∘ fun x : Bool × List (F2Pow m) => (some x.1, x.2)) =
        some ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, PMF.map_apply, ← psEval_eq]
    refine (tsum_congr fun x => ?_).trans (tsum_ite_eq b _)
    by_cases h : x = b <;> simp [h, Ne.symm]
  have hLeM1 : ∀ b : Bool, psEval T' (fun x y : F2Pow (m - 1) => x * y) (some b) ≤
      psEval T (fun x y : F2Pow (m - 1) => x * y) b := fun b => by
    have hProj : ∀ {β : Type} (p : PMF (β × List (F2Pow (m - 1)))) (y : β),
        p.map Prod.fst y = ∑' s, p (y, s) := fun p y => by
      classical
      rw [PMF.map_apply, tsum_prod']
      refine (tsum_congr fun x => ?_).trans (tsum_ite_eq y fun x => ∑' s, p (x, s))
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [psEval_eq, psEval_eq, hProj, hProj]
    exact tsum_le_tsum fun s => runWith_truncatePS_le _ Q T [] b s
  have hDistM := psEval_f2Pow_dist_ideal_le (d := m) T' hQ' (some true)
  have hDistM1 := psEval_f2Pow_dist_ideal_le (d := m - 1) T' hQ' (some true)
  have hDistMF := psEval_f2Pow_dist_ideal_le (d := m) T' hQ' (some false)
  have hDistM1F := psEval_f2Pow_dist_ideal_le (d := m - 1) T' hQ' (some false)
  have hSumBool : ∀ (d : ℕ),
      psAcceptProb T (fun x y : F2Pow d => x * y) +
      (psEval T (fun x y : F2Pow d => x * y) false).toReal = 1 := fun d => by
    rw [psAcceptProb_eq]
    have h := PMF.tsum_coe (psEval T (fun x y : F2Pow d => x * y))
    rw [tsum_fintype, Fintype.sum_bool] at h
    have ht1 : psEval T (fun x y : F2Pow d => x * y) true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have ht2 : psEval T (fun x y : F2Pow d => x * y) false ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hR := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add ht1 ht2, ENNReal.toReal_one] at hR
  have hLeT : (psEval T' (fun x y : F2Pow (m - 1) => x * y) (some true)).toReal ≤
      psAcceptProb T (fun x y : F2Pow (m - 1) => x * y) := by
    rw [psAcceptProb_eq]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (hLeM1 true)
  have hLeF : (psEval T' (fun x y : F2Pow (m - 1) => x * y) (some false)).toReal ≤
      (psEval T (fun x y : F2Pow (m - 1) => x * y) false).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (hLeM1 false)
  rw [hEqM true] at hDistM
  rw [hEqM false] at hDistMF
  rw [abs_le] at hDistM hDistM1 hDistMF hDistM1F
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hSumErr : ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) + ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ (m - 1)) =
      3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := by
    rw [h2m]; field_simp; ring
  have hDiff : |psAcceptProb T (fun x y : F2Pow m => x * y) -
      psAcceptProb T (fun x y : F2Pow (m - 1) => x * y)| ≤
      3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := by
    have hSM := hSumBool m
    have hSM1 := hSumBool (m - 1)
    rw [psAcceptProb_eq] at hSM hSM1 hLeT
    rw [psAcceptProb_eq, psAcceptProb_eq, abs_le]
    constructor <;> linarith [hDistM.1, hDistM.2, hDistM1.1, hDistM1.2, hDistMF.1, hDistMF.2,
      hDistM1F.1, hDistM1F.2, hLeT, hLeF, hSumErr]
  have h3 : (1 / 3 : ℝ) ≤ 3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := hSep.trans hDiff
  rw [le_div_iff₀ h2pos] at h3
  have hNatR : ((2 ^ m : ℕ) : ℝ) ≤ ((9 * Q ^ 2 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hNatR

/-- **`Lemma \ref{IsunKnown}` (`main.tex:553-555`) for `PSAlgo Bool`**: Any unbounded adaptive
`A : PSAlgo Bool` whose `Q`-query acceptance probabilities on `ℤ_2^m` and `ℤ_2^{m-1}` (`m ≥ 2`)
differ by at least `1 / 3` satisfies `2 ^ m ≤ 9 * Q ^ 2` (`Q ≥ √|G| / 3 = Ω(√|G|)`). -/
theorem lemma_isunKnown_psAlgo {m : ℕ} (hm : 2 ≤ m) (A : PSAlgo Bool) (Q : ℕ)
    (hSep : 1 / 3 ≤ |psAlgoAcceptProb A (fun x y : F2Pow m => x * y) Q -
      psAlgoAcceptProb A (fun x y : F2Pow (m - 1) => x * y) Q|) :
    2 ^ m ≤ 9 * Q ^ 2 := by
  have hQ := A.run_isQueryBounded Q
  have hDistM := psEval_f2Pow_dist_ideal_le (d := m) (A.run Q) hQ (some true)
  have hDistM1 := psEval_f2Pow_dist_ideal_le (d := m - 1) (A.run Q) hQ (some true)
  rw [abs_le] at hDistM hDistM1
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hSumErr : ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) + ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ (m - 1)) =
      3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := by
    rw [h2m]; field_simp; ring
  have hDiff : |psAlgoAcceptProb A (fun x y : F2Pow m => x * y) Q -
      psAlgoAcceptProb A (fun x y : F2Pow (m - 1) => x * y) Q| ≤
      3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := by
    rw [psAlgoAcceptProb_eq, psAlgoAcceptProb_eq, abs_le]
    constructor <;> linarith
  have h3 : (1 / 3 : ℝ) ≤ 3 * ((Q : ℝ) ^ 2) / ((2 : ℝ) ^ m) := hSep.trans hDiff
  rw [le_div_iff₀ h2pos] at h3
  have hNatR : ((2 ^ m : ℕ) : ℝ) ≤ ((9 * Q ^ 2 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hNatR

/-- **`Theorem \ref{lb04}` (`main.tex:574-585`) — PS-Model `Ω(√|G|)` Lower Bound for
`evenRankClass` (even on promised abelian groups, for all `0 < ε ≤ 1 / 4`)**: Any PS-model tester
`T : PSTester` with query bound `q : ℕ → ℕ` that accepts `ℤ_2^{2m}` with probability `≥ 2 / 3` and
accepts `ℤ_2^{2m-1}` (which is `1 / 4`-far from `evenRankClass`) with probability `≤ 1 / 3`
satisfies `2 ^ (2 * m) ≤ 9 * (q (2 ^ (2 * m))) ^ 2` (i.e. `q (2^{2m}) ≥ √|G| / 3 = Ω(√|G|)`). -/
theorem theorem_lb04_ps {ε : ℝ} (_hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (T : PSTester) (q : ℕ → ℕ)
    (hQB : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      IsAbelianGroupOp op → PSTranscriptBounded T op (q n))
    (hAcc : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      InClass evenRankClass op → 2 / 3 ≤ psAcceptProb T op)
    (hRej : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      IsAbelianGroupOp op → IsFarFromClass evenRankClass op ε → psAcceptProb T op ≤ 1 / 3)
    {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ 9 * (q (2 ^ (2 * m))) ^ 2 := by
  have : NeZero (2 ^ (2 * m)) := ⟨by positivity⟩
  have : NeZero (2 ^ (2 * m - 1)) := ⟨by positivity⟩
  have hCardEven : Fintype.card (F2Pow (2 * m)) = 2 ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hCardOdd : Fintype.card (F2Pow (2 * m - 1)) = 2 ^ (2 * m - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let eEven : F2Pow (2 * m) ≃ Fin (2 ^ (2 * m)) := Fintype.equivFinOfCardEq hCardEven
  let eOdd : F2Pow (2 * m - 1) ≃ Fin (2 ^ (2 * m - 1)) := Fintype.equivFinOfCardEq hCardOdd
  let opEven : Fin (2 ^ (2 * m)) → Fin (2 ^ (2 * m)) → Fin (2 ^ (2 * m)) :=
    transportOp (fun x y => x * y) eEven
  let opOdd : Fin (2 ^ (2 * m - 1)) → Fin (2 ^ (2 * m - 1)) → Fin (2 ^ (2 * m - 1)) :=
    transportOp (fun x y => x * y) eOdd
  have hAbEven : IsAbelianGroupOp opEven := isAbelianGroupOp_transportOp eEven
  have hAbOdd : IsAbelianGroupOp opOdd := isAbelianGroupOp_transportOp eOdd
  have hInEven : InClass evenRankClass opEven := by
    rw [inClass_iff]
    refine ⟨transportCommGroup eEven, fun x y => transportCommGroup_mul eEven x y, ?_⟩
    have hrank : groupRank (F2Pow (2 * m)) = 2 * m :=
      groupRank_prod_zmod_of_dvd (fun _ : Fin (2 * m) => 2) (fun _ => le_rfl)
        (fun _ _ => dvd_refl 2)
    have hInG : InClassGroup evenRankClass (OnGroup (transportCommGroup eEven)) := by
      rw [inClassGroup_evenRankClass_iff, ← groupRank_congr (transportCommMulEquiv eEven), hrank]
      exact ⟨m, by omega⟩
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInG
    exact isIsoClosed_evenRankClass.of_mulEquiv H (transportCommGroup eEven) eH.symm hH
  have hFarOdd : IsFarFromClass evenRankClass opOdd ε := by
    have h14 := z2Odd_vs_evenRank_quarter_far hm eOdd
    rw [isFarFromClass_iff] at h14 ⊢
    intro op' hop'
    have h := isFarFromOp_iff.mp (h14 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin (2 ^ (2 * m - 1))) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hAccEven : 2 / 3 ≤ psAcceptProb T (fun x y : F2Pow (2 * m) => x * y) := by
    have hA := hAcc (2 ^ (2 * m)) opEven hInEven
    rw [psAcceptProb_eq] at hA ⊢
    rw [psEval_congr_equiv T (fun x y : F2Pow (2 * m) => x * y) opEven eEven
      (fun x y => by simp [opEven, transportOp_apply])]
    exact hA
  have hRejOdd : psAcceptProb T (fun x y : F2Pow (2 * m - 1) => x * y) ≤ 1 / 3 := by
    have hR := hRej (2 ^ (2 * m - 1)) opOdd hAbOdd hFarOdd
    rw [psAcceptProb_eq] at hR ⊢
    rw [psEval_congr_equiv T (fun x y : F2Pow (2 * m - 1) => x * y) opOdd eOdd
      (fun x y => by simp [opOdd, transportOp_apply])]
    exact hR
  have hQEven : PSTranscriptBounded T (fun x y : F2Pow (2 * m) => x * y) (q (2 ^ (2 * m))) := by
    intro a seen tr hmem
    have hsim := runWith_map_state_local
      (OracleComp.withTranscript (psHandler (fun x y : F2Pow (2 * m) => x * y)))
      (OracleComp.withTranscript (psHandler opEven))
      (fun st : List (F2Pow (2 * m)) × OracleComp.Transcript psSpec => (st.1.map eEven, st.2))
      (fun pq ⟨sn, t⟩ => by
        cases pq with
        | sample =>
          simp only [OracleComp.withTranscript, psHandler_sample, PMF.map_comp]
          rw [← Probability.PMF.uniformOfFintype_map_equiv eEven, PMF.map_comp]
          congr 1; funext g
          dsimp only [Function.comp_apply]
          rw [internElem_map_inj eEven eEven.injective g sn]
        | mul i j =>
          simp only [OracleComp.withTranscript, psHandler_mul, List.getElem?_map]
          cases sn[i]? with
          | none => simp [PMF.map]
          | some x =>
            cases sn[j]? with
            | none => simp [PMF.map]
            | some y =>
              simp only [Option.map_some, PMF.map, PMF.pure_bind, Function.comp_apply]
              have hm' : opEven (eEven x) (eEven y) = eEven (x * y) := by
                simp [opEven, transportOp_apply]
              rw [hm', internElem_map_inj eEven eEven.injective (x * y) sn])
      T ([], [])
    have hmem' : (a, seen.map eEven, tr) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript (psHandler opEven))
          T ([], [])).support := by
      simp only [List.map_nil] at hsim
      rw [← hsim, PMF.mem_support_map_iff]
      exact ⟨(a, seen, tr), hmem, rfl⟩
    exact hQB (2 ^ (2 * m)) opEven hAbEven a (seen.map eEven) tr hmem'
  have hSep : 1 / 3 ≤ |psAcceptProb T (fun x y : F2Pow (2 * m) => x * y) -
      psAcceptProb T (fun x y : F2Pow (2 * m - 1) => x * y)| := by
    have h1 : 1 / 3 ≤ psAcceptProb T (fun x y : F2Pow (2 * m) => x * y) -
        psAcceptProb T (fun x y : F2Pow (2 * m - 1) => x * y) := by linarith
    exact h1.trans (le_abs_self _)
  exact lemma_isunKnown_ps (by omega) T hQEven hSep

/-- **`Theorem \ref{lb04}` (`main.tex:574-585`) for Halting `PSAlgo Bool`**: Every halting
`A : PSAlgo Bool` with monotone query budget `q` that tests `evenRankClass` (even promised to run
on abelian groups) for `0 < ε ≤ 1 / 4` satisfies `2 ^ (2 * m) ≤ 9 * (q (2 ^ (2 * m))) ^ 2`. -/
theorem theorem_lb04_psAlgo {ε : ℝ} (_hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (A : PSAlgo Bool) (q : ℕ → ℕ) (hq : Monotone q)
    (hhalt : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      IsAbelianGroupOp op → psEval (A.run (q n)) op none = 0)
    (hAcc : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      InClass evenRankClass op → 2 / 3 ≤ psAlgoAcceptProb A op (q n))
    (hRej : ∀ (n : ℕ) [NeZero n] (op : Fin n → Fin n → Fin n),
      IsAbelianGroupOp op → IsFarFromClass evenRankClass op ε →
      psAlgoAcceptProb A op (q n) ≤ 1 / 3)
    {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ 9 * (q (2 ^ (2 * m))) ^ 2 := by
  have : NeZero (2 ^ (2 * m)) := ⟨by positivity⟩
  have : NeZero (2 ^ (2 * m - 1)) := ⟨by positivity⟩
  have hCardEven : Fintype.card (F2Pow (2 * m)) = 2 ^ (2 * m) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hCardOdd : Fintype.card (F2Pow (2 * m - 1)) = 2 ^ (2 * m - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let eEven : F2Pow (2 * m) ≃ Fin (2 ^ (2 * m)) := Fintype.equivFinOfCardEq hCardEven
  let eOdd : F2Pow (2 * m - 1) ≃ Fin (2 ^ (2 * m - 1)) := Fintype.equivFinOfCardEq hCardOdd
  let opEven : Fin (2 ^ (2 * m)) → Fin (2 ^ (2 * m)) → Fin (2 ^ (2 * m)) :=
    transportOp (fun x y => x * y) eEven
  let opOdd : Fin (2 ^ (2 * m - 1)) → Fin (2 ^ (2 * m - 1)) → Fin (2 ^ (2 * m - 1)) :=
    transportOp (fun x y => x * y) eOdd
  have hAbOdd : IsAbelianGroupOp opOdd := isAbelianGroupOp_transportOp eOdd
  have hInEven : InClass evenRankClass opEven := by
    rw [inClass_iff]
    refine ⟨transportCommGroup eEven, fun x y => transportCommGroup_mul eEven x y, ?_⟩
    have hrank : groupRank (F2Pow (2 * m)) = 2 * m :=
      groupRank_prod_zmod_of_dvd (fun _ : Fin (2 * m) => 2) (fun _ => le_rfl)
        (fun _ _ => dvd_refl 2)
    have hInG : InClassGroup evenRankClass (OnGroup (transportCommGroup eEven)) := by
      rw [inClassGroup_evenRankClass_iff, ← groupRank_congr (transportCommMulEquiv eEven), hrank]
      exact ⟨m, by omega⟩
    obtain ⟨H, ⟨eH⟩, hH⟩ := inClassGroup_iff.mp hInG
    exact isIsoClosed_evenRankClass.of_mulEquiv H (transportCommGroup eEven) eH.symm hH
  have hFarOdd : IsFarFromClass evenRankClass opOdd ε := by
    have h14 := z2Odd_vs_evenRank_quarter_far hm eOdd
    rw [isFarFromClass_iff] at h14 ⊢
    intro op' hop'
    have h := isFarFromOp_iff.mp (h14 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin (2 ^ (2 * m - 1))) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hAccEven : 2 / 3 ≤ psAlgoAcceptProb A (fun x y : F2Pow (2 * m) => x * y)
      (q (2 ^ (2 * m))) := by
    have hA := hAcc (2 ^ (2 * m)) opEven hInEven
    rw [psAlgoAcceptProb_eq] at hA ⊢
    rw [psEval_congr_equiv (A.run _) (fun x y : F2Pow (2 * m) => x * y)
      opEven eEven (fun x y => by simp [opEven, transportOp_apply])]
    exact hA
  have hqLe : q (2 ^ (2 * m - 1)) ≤ q (2 ^ (2 * m)) :=
    hq (Nat.pow_le_pow_right (by omega) (by omega))
  have hRejOdd : psAlgoAcceptProb A (fun x y : F2Pow (2 * m - 1) => x * y)
      (q (2 ^ (2 * m))) ≤ 1 / 3 := by
    have hR := hRej (2 ^ (2 * m - 1)) opOdd hAbOdd hFarOdd
    rw [psAlgoAcceptProb_eq] at hR ⊢
    rw [psEval_congr_equiv (A.run _) (fun x y : F2Pow (2 * m - 1) => x * y)
      opOdd eOdd (fun x y => by simp [opOdd, transportOp_apply]),
      psAlgo_eval_eq_of_halt A hqLe opOdd (hhalt (2 ^ (2 * m - 1)) opOdd hAbOdd) true]
    exact hR
  have hSep : 1 / 3 ≤ |psAlgoAcceptProb A (fun x y : F2Pow (2 * m) => x * y) (q (2 ^ (2 * m))) -
      psAlgoAcceptProb A (fun x y : F2Pow (2 * m - 1) => x * y) (q (2 ^ (2 * m)))| := by
    have h1 : 1 / 3 ≤ psAlgoAcceptProb A (fun x y : F2Pow (2 * m) => x * y) (q (2 ^ (2 * m))) -
        psAlgoAcceptProb A (fun x y : F2Pow (2 * m - 1) => x * y) (q (2 ^ (2 * m))) := by linarith
    exact h1.trans (le_abs_self _)
  exact lemma_isunKnown_psAlgo (by omega) A (q (2 ^ (2 * m))) hSep

/-- **Introduction Theorem 1.4 (`main.tex:97-99`)**: There exists an isomorphism-closed subclass
`𝒞` of finite abelian groups (`evenRankClass`) such that every PS-model tester for `𝒞` with
`0 < ε < 1 / 4` (in fact `0 < ε ≤ 1 / 4`) makes at least `√|G| / 3 = Ω(√|G|)` queries on
infinitely many sizes (`|G| = 2^{2m}`). -/
theorem intro_thm_1_4 :
    ∃ 𝒞 : AbelianClass, IsIsoClosed 𝒞 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
        ∀ (T : PSTester) (q : ℕ → ℕ), IsPSTester T 𝒞 ε q →
          ∀ m ≥ 1, 2 ^ (2 * m) ≤ 9 * (q (2 ^ (2 * m))) ^ 2 :=
  ⟨evenRankClass, isIsoClosed_evenRankClass, fun hε hε4 T q hT _ hm =>
    theorem_lb04_ps hε (le_of_lt hε4) T q
      (fun n _ op _ => hT.queryBounded n op)
      (fun n _ op hIn => hT.accept n op hIn)
      (fun n _ op _ hFar => hT.reject n op hFar) hm⟩

end Papers.arxiv_2606_23162

