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

public import Papers.arxiv_2606_23162.LowerBoundsFSLazy
public import Papers.arxiv_2606_23162.QuarterFarZ4
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FS-Model `Ω(|G|^{1/4})` Lower Bounds (`Lemma \ref{IsoKnown}`, `Theorem \ref{lb03}`, Intro Thm 1.3)

Establishes the `Ω(|G|^{1/4})` FS-model lower bounds of `arXiv:2606.23162`:

1. **`Lemma \ref{IsoKnown}` (`main.tex:548-550`)**: Couples `lazyBijHandler G` (from
   `LowerBoundsFSLazy`) to the group-independent ideal free `ℤ_4`-module handler `idealZ4Handler`,
   proving any `Q`-query FS-model algorithm distinguishing `H₁ = ℤ_4^m` from
   `H₂ = ℤ_4^{m-1} × ℤ_2^2` (`m ≥ 1`) with advantage `≥ 1 / 3` satisfies `2 ^ m ≤ 81 * Q ^ 2`
   (hence `4 ^ m ≤ 6561 * Q ^ 4`).
2. **`Theorem \ref{lb03}` and Intro Theorem 1.3 (`main.tex:92-94, 562-570`)**: Combining
   `lemma_isoKnown_fs` with `QuarterFarZ4.z4Pow_vs_z4Pow_mul_z2Sq_quarter_far`, proves any FS-model
   tester for `isoZ4PowClass` with `0 < ε ≤ 1 / 4` makes `Ω(|G|^{1/4})` queries.

## Main results

* `lemma_isoKnown_fs`: `Lemma \ref{IsoKnown}` (`main.tex:548-550`).
* `z4Z2_quarter_far_from_isoZ4PowClass`: `1 / 4`-farness of `ℤ_4^{m-1} × ℤ_2^2` from
  `isoZ4PowClass`.
* `theorem_lb03_fs`, `intro_thm_1_3`: `Theorem \ref{lb03}` and Introduction Theorem 1.3.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Ideal Free `ℤ_4`-Module Handler and Tape Coupling -/

private def evalZ4Vec {G : Type} [CommGroup G] {R : ℕ} (B : Fin R → G)
    (c : Fin R → ZMod 4) : G :=
  ∏ k : Fin R, (B k) ^ (c k).val

private theorem pow_mod_four_eq {G : Type} [CommGroup G] (h4 : ∀ x : G, x ^ 4 = 1)
    (x : G) (n : ℕ) : x ^ (n % 4) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4 x, one_pow, one_mul]

private theorem evalZ4Vec_add {G : Type} [CommGroup G] (h4 : ∀ x : G, x ^ 4 = 1)
    {R : ℕ} (B : Fin R → G) (c₁ c₂ : Fin R → ZMod 4) :
    evalZ4Vec B (c₁ + c₂) = evalZ4Vec B c₁ * evalZ4Vec B c₂ := by
  unfold evalZ4Vec
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.add_apply, ZMod.val_add, pow_mod_four_eq h4, pow_add]

private theorem evalZ4Vec_single {G : Type} [CommGroup G] {R : ℕ} (B : Fin R → G)
    (k : Fin R) : evalZ4Vec B (Pi.single k (1 : ZMod 4)) = B k := by
  unfold evalZ4Vec
  rw [Finset.prod_eq_single k]
  · simp only [Pi.single_eq_same]
    have h1 : (1 : ZMod 4).val = 1 := rfl
    rw [h1, pow_one]
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem evalZ4Vec_congr_lt {G : Type} [CommGroup G] {R : ℕ}
    {B₁ B₂ : Fin R → G} {r : ℕ} (hAgree : ∀ k : Fin R, k.val < r → B₁ k = B₂ k)
    {c : Fin R → ZMod 4} (hc : ∀ k : Fin R, r ≤ k.val → c k = 0) :
    evalZ4Vec B₁ c = evalZ4Vec B₂ c := by
  unfold evalZ4Vec
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k.val < r
  · rw [hAgree k hk]
  · rw [hc k (by omega)]; simp

private def mapTbl {N R : ℕ} {G : Type} [CommGroup G] (B : Fin R → G)
    (tbl : List (Fin N × (Fin R → ZMod 4))) : List (Fin N × G) :=
  tbl.map fun p => (p.1, evalZ4Vec B p.2)

private def IdealZ4OK {N R : ℕ} (r : ℕ) (tbl : List (Fin N × (Fin R → ZMod 4))) : Prop :=
  ValidTbl tbl ∧ ∀ p ∈ tbl, ∀ k : Fin R, r ≤ k.val → p.2 k = 0

private def GoodZ4Tape {N R : ℕ} {G : Type} [CommGroup G] (B : Fin R → G)
    (tbl : List (Fin N × (Fin R → ZMod 4))) : Prop :=
  ∀ p ∈ tbl, ∀ q ∈ tbl, p.2 ≠ q.2 → evalZ4Vec B p.2 ≠ evalZ4Vec B q.2

private theorem validTbl_mapTbl {N R : ℕ} {G : Type} [CommGroup G] (B : Fin R → G)
    {tbl : List (Fin N × (Fin R → ZMod 4))} (hV : ValidTbl tbl) (hG : GoodZ4Tape B tbl) :
    ValidTbl (mapTbl B tbl) := by
  constructor
  · have h1 : (mapTbl B tbl).map Prod.fst = tbl.map Prod.fst := by
      simp [mapTbl, Function.comp_def]
    rw [h1]; exact hV.1
  · have h2 : (mapTbl B tbl).map Prod.snd = (tbl.map Prod.snd).map (evalZ4Vec B) := by
      simp [mapTbl, Function.comp_def]
    rw [h2]
    refine List.Nodup.map_on ?_ hV.2
    intro c₁ hc₁ c₂ hc₂ hEq
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hc₁
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hc₂
    by_contra hne
    exact hG p₁ hp₁ p₂ hp₂ hne hEq

private theorem mapTbl_congr_lt {N R : ℕ} {G : Type} [CommGroup G]
    {B₁ B₂ : Fin R → G} {r : ℕ} (hAgree : ∀ k : Fin R, k.val < r → B₁ k = B₂ k)
    {tbl : List (Fin N × (Fin R → ZMod 4))} (hOK : IdealZ4OK r tbl) :
    mapTbl B₁ tbl = mapTbl B₂ tbl := by
  unfold mapTbl
  refine List.map_congr_left fun p hp => ?_
  exact Prod.ext rfl (evalZ4Vec_congr_lt hAgree (hOK.2 p hp))

private def resolveLabelIdeal {N R : ℕ} (u : Fin N)
    (st : ℕ × List (Fin N × (Fin R → ZMod 4))) :
    (Fin R → ZMod 4) × ℕ × List (Fin N × (Fin R → ZMod 4)) :=
  match lookupL u st.2 with
  | some c => (c, st)
  | none =>
    if hr : st.1 < R then
      let c : Fin R → ZMod 4 := Pi.single ⟨st.1, hr⟩ 1
      (c, (st.1 + 1, st.2 ++ [(u, c)]))
    else (0, st)

private noncomputable def resolveVecIdeal {N R : ℕ} [NeZero N] (c : Fin R → ZMod 4)
    (st : ℕ × List (Fin N × (Fin R → ZMod 4))) :
    PMF (Fin N × ℕ × List (Fin N × (Fin R → ZMod 4))) :=
  match lookupG c st.2 with
  | some w => PMF.pure (w, st)
  | none =>
    if h : (unseenL st.2).Nonempty then
      (Probability.PMF.uniformOfFinset (unseenL st.2) h).map fun w =>
        (w, (st.1, st.2 ++ [(w, c)]))
    else PMF.pure (0, st)

/-- Group-independent ideal free `ℤ_4`-module FS-model oracle handler. -/
private noncomputable def idealZ4Handler {N R : ℕ} [NeZero N] :
    (q : Fin N × Fin N) → StateT (ℕ × List (Fin N × (Fin R → ZMod 4))) PMF (fsSpec N q) :=
  fun (u, v) st =>
    let x₁ := resolveLabelIdeal u st
    let x₂ := resolveLabelIdeal v x₁.2
    resolveVecIdeal (x₁.1 + x₂.1) x₂.2

/-- Ideal group-independent output distribution of an FS-model program `P`. -/
private noncomputable def idealZ4Eval {N R : ℕ} [NeZero N] {α : Type}
    (P : ProbOracleComp (fsSpec N) α) : PMF α :=
  (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) P (0, [])).map Prod.fst

private theorem resolveLabelIdeal_ok {N R : ℕ} (u : Fin N) {r : ℕ}
    {tbl : List (Fin N × (Fin R → ZMod 4))} (hOK : IdealZ4OK r tbl) (hr : r < R) :
    let res := resolveLabelIdeal u (r, tbl)
    IdealZ4OK res.2.1 res.2.2 ∧ r ≤ res.2.1 ∧ res.2.1 ≤ r + 1 ∧ res.2.2.length ≤ tbl.length + 1 ∧
      (∀ p ∈ tbl, p ∈ res.2.2) ∧ (∀ k : Fin R, res.2.1 ≤ k.val → res.1 k = 0) := by
  dsimp only [resolveLabelIdeal]
  cases hL : lookupL u tbl with
  | some c =>
    dsimp only
    have hmem : (u, c) ∈ tbl := (lookupL_eq_some_iff hOK.1.1).mp hL
    exact ⟨hOK, le_rfl, by omega, by omega, fun p hp => hp, hOK.2 (u, c) hmem⟩
  | none =>
    simp only [hr, ↓reduceDIte]
    have huNot : u ∉ tbl.map Prod.fst := lookupL_eq_none_iff.mp hL
    have hcNot : Pi.single (⟨r, hr⟩ : Fin R) (1 : ZMod 4) ∉ tbl.map Prod.snd := by
      rw [List.mem_map]; rintro ⟨p, hp, hpEq⟩
      have h0 := hOK.2 p hp ⟨r, hr⟩ le_rfl
      rw [hpEq, Pi.single_eq_same] at h0
      exact (by decide : (1 : ZMod 4) ≠ 0) h0
    refine ⟨⟨validTbl_append hOK.1 huNot hcNot, fun p hp k hk => ?_⟩,
      by omega, le_rfl, by simp, fun p hp => List.mem_append_left _ hp, fun k hk => ?_⟩
    · rcases List.mem_append.mp hp with hp' | hp'
      · exact hOK.2 p hp' k (by omega)
      · rw [List.mem_singleton.mp hp']
        exact Pi.single_eq_of_ne (fun h => by
          have hv : k.val = r := congrArg Fin.val h; omega) _
    · exact Pi.single_eq_of_ne (fun h => by
        have hv : k.val = r := congrArg Fin.val h; omega) _

private theorem resolveVecIdeal_ok {N R : ℕ} [NeZero N] {c : Fin R → ZMod 4} {r : ℕ}
    {tbl : List (Fin N × (Fin R → ZMod 4))} (hOK : IdealZ4OK r tbl)
    (hc : ∀ k : Fin R, r ≤ k.val → c k = 0) (hLen : tbl.length < N)
    {w : Fin N} {r' : ℕ} {tbl' : List (Fin N × (Fin R → ZMod 4))}
    (hm : (w, r', tbl') ∈ (resolveVecIdeal c (r, tbl)).support) :
    IdealZ4OK r' tbl' ∧ r' = r ∧ tbl'.length ≤ tbl.length + 1 ∧
      ∀ p ∈ tbl, p ∈ tbl' := by
  unfold resolveVecIdeal at hm
  cases hG : lookupG c tbl with
  | some w₀ =>
    simp only [hG, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨hOK, rfl, by omega, fun p hp => hp⟩
  | none =>
    have hUL : (unseenL tbl).Nonempty := Finset.card_pos.mp (by rw [card_unseenL hOK.1.1]; omega)
    simp only [hG, hUL, ↓reduceDIte, PMF.mem_support_map_iff,
      Probability.PMF.mem_support_uniformOfFinset_iff, Prod.mk.injEq] at hm
    obtain ⟨w₁, hw₁, rfl, rfl, rfl⟩ := hm
    have hcNot : c ∉ tbl.map Prod.snd := lookupG_eq_none_iff.mp hG
    refine ⟨⟨validTbl_append hOK.1 (Finset.mem_filter.mp hw₁).2 hcNot, fun p hp k hk => ?_⟩,
      rfl, by simp, fun p hp => List.mem_append_left _ hp⟩
    rcases List.mem_append.mp hp with hp' | hp'
    · exact hOK.2 p hp' k hk
    · rw [List.mem_singleton.mp hp']; exact hc k hk

private theorem idealZ4_support_ok {N R : ℕ} [NeZero N] {α : Type}
    (P : ProbOracleComp (fsSpec N) α) {k : ℕ} (hk : ProbOracleComp.IsQueryBounded P k) :
    ∀ (r : ℕ) (tbl : List (Fin N × (Fin R → ZMod 4))),
      IdealZ4OK r tbl → r + 2 * k ≤ R → tbl.length + 3 * k ≤ N →
      ∀ (a : α) (r' : ℕ) (tbl' : List (Fin N × (Fin R → ZMod 4))),
        (a, r', tbl') ∈ (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) P
          (r, tbl)).support →
        IdealZ4OK r' tbl' ∧ r ≤ r' ∧ r' ≤ r + 2 * k ∧
          tbl'.length ≤ tbl.length + 3 * k ∧ (∀ p ∈ tbl, p ∈ tbl') := by
  induction hk with
  | pure b n =>
    intro r tbl hOK _ _ a r' tbl' hm
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    obtain ⟨rfl, hr', htbl'⟩ : a = b ∧ r' = r ∧ tbl' = tbl := by simpa [Prod.mk.injEq] using hm
    rw [hr', htbl']
    exact ⟨hOK, le_rfl, by omega, by omega, fun p hp => hp⟩
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      intro r tbl hOK hr hlen a r' tbl' hm
      have hEq : OracleComp.query (Sum.inl m) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]
      rw [hEq, ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨i, _, hi⟩ := hm
      dsimp only [Sum.elim] at hr hlen ⊢
      simpa using ih i r tbl hOK (by omega) (by omega) a r' tbl' hi
    | inr pq =>
      rcases pq with ⟨u, v⟩
      intro r tbl hOK hr hlen a r' tbl' hm
      dsimp only [Sum.elim] at hr hlen ⊢
      change (a, r', tbl') ∈
        (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R))
          (ProbOracleComp.query (u, v) >>= cont) (r, tbl)).support at hm
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨w, r3, tbl3⟩, h1, h2⟩ := hm
      dsimp only [idealZ4Handler] at h1
      have hRes1 := resolveLabelIdeal_ok u hOK (by omega)
      set x₁ := resolveLabelIdeal u (r, tbl)
      have hRes2 := resolveLabelIdeal_ok v hRes1.1 (by omega)
      set x₂ := resolveLabelIdeal v x₁.2
      have hSum0 : ∀ k : Fin R, x₂.2.1 ≤ k.val → (x₁.1 + x₂.1) k = 0 := fun k hk => by
        rw [Pi.add_apply, hRes1.2.2.2.2.2 k (by omega), hRes2.2.2.2.2.2 k hk, add_zero]
      have hRes3 := resolveVecIdeal_ok hRes2.1 hSum0 (by omega) h1
      have hih := ih w r3 tbl3 hRes3.1 (by omega) (by omega) a r' tbl' h2
      refine ⟨hih.1, by omega, by omega, by omega, fun p hp =>
        hih.2.2.2.2 p (hRes3.2.2.2 p (hRes2.2.2.2.2.1 p (hRes1.2.2.2.2.1 p hp)))⟩

private def agreeSet {G : Type} [Fintype G] [DecidableEq G] {R : ℕ}
    (B : Fin R → G) (r : ℕ) : Finset (Fin R → G) :=
  Finset.univ.filter fun B' => ∀ k : Fin R, k.val < r → B' k = B k

private theorem agreeSet_zero {G : Type} [Fintype G] [DecidableEq G] {R : ℕ}
    (B : Fin R → G) : agreeSet B 0 = Finset.univ := by
  ext B'; simp [agreeSet]

private theorem sum_agreeSet_step {G : Type} [Fintype G] [DecidableEq G] {R : ℕ}
    (B : Fin R → G) {r : ℕ} (hr : r < R) (f : (Fin R → G) → ENNReal) :
    ∑ B' ∈ agreeSet B r, f B' =
      ∑ g : G, ∑ B' ∈ agreeSet (Function.update B ⟨r, hr⟩ g) (r + 1), f B' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := agreeSet B r) (t := (Finset.univ : Finset G))
    (g := fun B' => B' ⟨r, hr⟩) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext B'
  simp only [Finset.mem_filter, agreeSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    by_cases hkr : k = ⟨r, hr⟩
    · subst hkr; simp [h2]
    · have hklt : k.val < r := by
        have hne : k.val ≠ r := fun h => hkr (Fin.ext h)
        omega
      rw [Function.update_of_ne hkr, h1 k hklt]
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have hne : k ≠ ⟨r, hr⟩ := fun heq => by
        have hv : k.val = r := congrArg Fin.val heq; omega
      have h' := h k (by omega)
      rwa [Function.update_of_ne hne] at h'
    · simpa using h ⟨r, hr⟩ (Nat.lt_succ_self r)

private theorem card_agreeSet {G : Type} [Fintype G] [DecidableEq G] {R : ℕ}
    (B : Fin R → G) {r : ℕ} (hr : r ≤ R) :
    (agreeSet B r).card = Fintype.card G ^ (R - r) := by
  obtain ⟨d, hd⟩ : ∃ d, R - r = d := ⟨R - r, rfl⟩
  induction d generalizing r B with
  | zero =>
    have hEq : agreeSet B r = {B} := by
      ext B'
      simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun k => h k (by omega), fun h k _ => congrFun h k⟩
    rw [hd, hEq, Finset.card_singleton, pow_zero]
  | succ d' ih =>
    have hrlt : r < R := by omega
    have hsum := sum_agreeSet_step B hrlt (fun _ => (1 : ENNReal))
    have hL : ∑ _B' ∈ agreeSet B r, (1 : ENNReal) = ((agreeSet B r).card : ENNReal) := by
      simp
    have hR : (∑ g : G, ∑ _B' ∈ agreeSet (Function.update B ⟨r, hrlt⟩ g) (r + 1), (1 : ENNReal)) =
        ((Fintype.card G ^ (d' + 1) : ℕ) : ENNReal) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ∀ g : G, (agreeSet (Function.update B ⟨r, hrlt⟩ g) (r + 1)).card =
          Fintype.card G ^ d' := fun g =>
        (ih (Function.update B ⟨r, hrlt⟩ g) (r := r + 1) (by omega) (by omega)).trans
          (by congr 1; omega)
      simp_rw [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']
      push_cast; rfl
    rw [hL, hR] at hsum
    rw [hd]
    exact Nat.cast_injective hsum

private theorem idealZ4_good_le_lazyBij {N R : ℕ} [NeZero N] (G : Type) [Fintype G]
    [DecidableEq G] [CommGroup G] (hCard : Fintype.card G = N) (h4 : ∀ x : G, x ^ 4 = 1)
    {α : Type} (S : Set α) (P : ProbOracleComp (fsSpec N) α) {k : ℕ}
    (hk : ProbOracleComp.IsQueryBounded P k) :
    ∀ (r : ℕ) (tbl : List (Fin N × (Fin R → ZMod 4))) (B : Fin R → G),
      IdealZ4OK r tbl → GoodZ4Tape B tbl → r + 2 * k ≤ R → tbl.length + 3 * k ≤ N →
      ((N : ENNReal)⁻¹ ^ (R - r)) *
        ∑ B' ∈ agreeSet B r,
          (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) P (r, tbl)).toOuterMeasure
            {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} ≤
      ((ProbOracleComp.runWith (lazyBijHandler G) P (mapTbl B tbl)).map
        Prod.fst).toOuterMeasure S := by
  have hBindMeas : ∀ {γ δ : Type} (p : PMF γ) (f : γ → PMF δ) (E : Set δ),
      (p.bind f).toOuterMeasure E = ∑' x, p x * (f x).toOuterMeasure E := by
    intro γ δ p f E
    rw [PMF.toOuterMeasure_apply]
    have h1 : ∀ y, E.indicator (p.bind f) y = ∑' x, p x * E.indicator (f x) y := fun y => by
      by_cases hy : y ∈ E
      · simp only [Set.indicator_of_mem hy, PMF.bind_apply]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [h1]; rw [tsum_comm]
    refine tsum_congr fun x => by rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  induction hk with
  | pure a n =>
    intro r tbl B _ _ hr _
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceIte]
      calc ((N : ENNReal)⁻¹ ^ (R - r)) *
            ∑ B' ∈ agreeSet B r,
              (PMF.pure (a, r, tbl)).toOuterMeasure {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2}
          ≤ ((N : ENNReal)⁻¹ ^ (R - r)) * ∑ _B' ∈ agreeSet B r, (1 : ENNReal) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B' _ => ?_) bot_le
            rw [PMF.toOuterMeasure_pure_apply]; split_ifs <;> simp
        _ = ((N : ENNReal)⁻¹ ^ (R - r)) * ((N : ENNReal) ^ (R - r)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_agreeSet B (by omega), hCard]
            push_cast; rfl
        _ = 1 := by
            rw [← mul_pow, ENNReal.inv_mul_cancel
              (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N), one_pow]
    · have hzero : ∀ B' ∈ agreeSet B r,
          (PMF.pure (a, r, tbl)).toOuterMeasure {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} = 0 :=
        fun B' _ => by
          rw [PMF.toOuterMeasure_pure_apply]
          simp [ha]
      rw [Finset.sum_eq_zero hzero, mul_zero]; exact bot_le
  | liftBind q cont n hcont ih =>
    cases q with
    | inl m =>
      intro r tbl B hOK hGood hr hlen
      have hEq : OracleComp.query (Sum.inl m) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin m) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]
      rw [hEq, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      simp_rw [hBindMeas, tsum_fintype]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ENNReal)⁻¹ ^ (R - r)), mul_assoc]
      dsimp only [Sum.elim] at hr hlen
      exact mul_le_mul_of_nonneg_left (ih i r tbl B hOK hGood (by omega) (by omega)) bot_le
    | inr pq =>
      rcases pq with ⟨u, v⟩
      intro r tbl B hOK hGood hr hlen
      dsimp only [Sum.elim] at hr hlen
      change ((N : ENNReal)⁻¹ ^ (R - r)) * ∑ B' ∈ agreeSet B r,
          (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R))
            (ProbOracleComp.query (u, v) >>= cont) (r, tbl)).toOuterMeasure
            {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} ≤
        ((ProbOracleComp.runWith (lazyBijHandler G)
          (ProbOracleComp.query (u, v) >>= cont) (mapTbl B tbl)).map Prod.fst).toOuterMeasure S
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [idealZ4Handler, lazyBijHandler_apply]
      -- Step helper: one `resolveLabel` coupling step (used for `u` and then for `v`).
      have hStepLabel : ∀ (lbl : Fin N) (r₀ : ℕ) (tbl₀ : List (Fin N × (Fin R → ZMod 4)))
          (B₀ : Fin R → G) (hOK₀ : IdealZ4OK r₀ tbl₀) (hGood₀ : GoodZ4Tape B₀ tbl₀)
          (hr₀ : r₀ < R) (hlen₀ : tbl₀.length < N)
          (FId : (Fin R → ZMod 4) → ℕ × List (Fin N × (Fin R → ZMod 4)) →
            PMF (α × ℕ × List (Fin N × (Fin R → ZMod 4))))
          (FLz : G → List (Fin N × G) → PMF (α × List (Fin N × G))),
          (∀ x, x ∈ (FId (resolveLabelIdeal lbl (r₀, tbl₀)).1
              (resolveLabelIdeal lbl (r₀, tbl₀)).2).support →
            ∀ p ∈ (resolveLabelIdeal lbl (r₀, tbl₀)).2.2, p ∈ x.2.2) →
          (∀ (c : Fin R → ZMod 4) (r₁ : ℕ) (tbl₁ : List (Fin N × (Fin R → ZMod 4)))
            (B₁ : Fin R → G),
            IdealZ4OK r₁ tbl₁ → GoodZ4Tape B₁ tbl₁ → r₁ ≤ R →
            (c, r₁, tbl₁) = resolveLabelIdeal lbl (r₀, tbl₀) →
            (∀ k : Fin R, k.val < r₀ → B₁ k = B₀ k) →
            ((N : ENNReal)⁻¹ ^ (R - r₁)) * ∑ B' ∈ agreeSet B₁ r₁,
              (FId c (r₁, tbl₁)).toOuterMeasure {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} ≤
            ((FLz (evalZ4Vec B₁ c) (mapTbl B₁ tbl₁)).map Prod.fst).toOuterMeasure S) →
          ((N : ENNReal)⁻¹ ^ (R - r₀)) * ∑ B' ∈ agreeSet B₀ r₀,
            (FId (resolveLabelIdeal lbl (r₀, tbl₀)).1
              (resolveLabelIdeal lbl (r₀, tbl₀)).2).toOuterMeasure
              {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} ≤
          (((resolveLabelLazy lbl (mapTbl B₀ tbl₀)).bind fun y => FLz y.1 y.2).map
            Prod.fst).toOuterMeasure S := by
        intro lbl r₀ tbl₀ B₀ hOK₀ hGood₀ hr₀ hlen₀ FId FLz hMono hCont
        have hVmap : ValidTbl (mapTbl B₀ tbl₀) := validTbl_mapTbl B₀ hOK₀.1 hGood₀
        rw [resolveLabelLazy_eq]
        cases hL : lookupL lbl tbl₀ with
        | some c =>
          have hmem : (lbl, c) ∈ tbl₀ := (lookupL_eq_some_iff hOK₀.1.1).mp hL
          have hmemM : (lbl, evalZ4Vec B₀ c) ∈ mapTbl B₀ tbl₀ :=
            List.mem_map.mpr ⟨(lbl, c), hmem, rfl⟩
          have hLM : lookupL lbl (mapTbl B₀ tbl₀) = some (evalZ4Vec B₀ c) :=
            (lookupL_eq_some_iff hVmap.1).mpr hmemM
          rw [hLM, PMF.pure_bind]
          have hResEq : resolveLabelIdeal lbl (r₀, tbl₀) = (c, r₀, tbl₀) := by
            simp [resolveLabelIdeal, hL]
          rw [hResEq]
          exact hCont c r₀ tbl₀ B₀ hOK₀ hGood₀ (by omega) hResEq.symm (fun _ _ => rfl)
        | none =>
          have hNot : lbl ∉ tbl₀.map Prod.fst := lookupL_eq_none_iff.mp hL
          have hNotM : lbl ∉ (mapTbl B₀ tbl₀).map Prod.fst := by
            simpa [mapTbl, Function.comp_def] using hNot
          have hLM : lookupL lbl (mapTbl B₀ tbl₀) = none := lookupL_eq_none_iff.mpr hNotM
          have hUG : (unseenG (mapTbl B₀ tbl₀)).Nonempty :=
            Finset.card_pos.mp (by rw [card_unseenG hVmap.2, hCard, mapTbl, List.length_map]; omega)
          rw [hLM]
          simp only [hUG, ↓reduceDIte, PMF.bind_map, PMF.map_bind]
          rw [hBindMeas, tsum_fintype]
          have hResEq : resolveLabelIdeal lbl (r₀, tbl₀) =
              (Pi.single ⟨r₀, hr₀⟩ 1, r₀ + 1, tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)]) := by
            simp [resolveLabelIdeal, hL, hr₀]
          rw [hResEq] at hMono ⊢
          have hOK₁ := resolveLabelIdeal_ok lbl hOK₀ hr₀
          rw [hResEq] at hOK₁
          rw [sum_agreeSet_step B₀ hr₀,
            show R - r₀ = (R - (r₀ + 1)) + 1 by omega, pow_succ', mul_assoc, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun g _ => ?_
          set B₁ := Function.update B₀ ⟨r₀, hr₀⟩ g
          have hAgree0 : ∀ k : Fin R, k.val < r₀ → B₁ k = B₀ k := fun k hk =>
            Function.update_of_ne (fun heq => by
              have hv : k.val = r₀ := congrArg Fin.val heq; omega) _ _
          have hMap0 : mapTbl B₁ tbl₀ = mapTbl B₀ tbl₀ := mapTbl_congr_lt hAgree0 hOK₀
          have hEvalS : evalZ4Vec B₁ (Pi.single ⟨r₀, hr₀⟩ 1) = g := by
            rw [evalZ4Vec_single]; simp [B₁]
          by_cases hg : g ∈ unseenG (mapTbl B₀ tbl₀)
          · have hGood₁ : GoodZ4Tape B₁ (tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)]) := by
              intro p₁ hp₁ p₂ hp₂ hne heq
              have hneG : g ∉ (mapTbl B₀ tbl₀).map Prod.snd := (Finset.mem_filter.mp hg).2
              rcases List.mem_append.mp hp₁ with hp₁' | hp₁' <;>
                rcases List.mem_append.mp hp₂ with hp₂' | hp₂'
              · rw [evalZ4Vec_congr_lt hAgree0 (hOK₀.2 p₁ hp₁'),
                  evalZ4Vec_congr_lt hAgree0 (hOK₀.2 p₂ hp₂')] at heq
                exact hGood₀ p₁ hp₁' p₂ hp₂' hne heq
              · rw [List.mem_singleton.mp hp₂'] at heq
                rw [evalZ4Vec_congr_lt hAgree0 (hOK₀.2 p₁ hp₁'), hEvalS] at heq
                exact hneG (List.mem_map.mpr ⟨(p₁.1, evalZ4Vec B₀ p₁.2),
                  List.mem_map.mpr ⟨p₁, hp₁', rfl⟩, heq⟩)
              · rw [List.mem_singleton.mp hp₁'] at heq
                rw [hEvalS, evalZ4Vec_congr_lt hAgree0 (hOK₀.2 p₂ hp₂')] at heq
                exact hneG (List.mem_map.mpr ⟨(p₂.1, evalZ4Vec B₀ p₂.2),
                  List.mem_map.mpr ⟨p₂, hp₂', rfl⟩, heq.symm⟩)
              · rw [List.mem_singleton.mp hp₁', List.mem_singleton.mp hp₂'] at hne
                exact hne rfl
            have hMap₁ : mapTbl B₁ (tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)]) =
                mapTbl B₀ tbl₀ ++ [(lbl, g)] := by
              unfold mapTbl
              rw [List.map_append, List.map_singleton, hEvalS]
              exact congrArg (· ++ [(lbl, g)]) hMap0
            have hCardLe : ((unseenG (mapTbl B₀ tbl₀)).card : ENNReal) ≤ (N : ENNReal) := by
              rw [card_unseenG hVmap.2, hCard]; exact_mod_cast Nat.sub_le N _
            have hInvLe : (N : ENNReal)⁻¹ ≤ ((unseenG (mapTbl B₀ tbl₀)).card : ENNReal)⁻¹ :=
              ENNReal.inv_le_inv.mpr hCardLe
            simp only [Probability.PMF.uniformOfFinset_apply, hg, ↓reduceIte, Function.comp_apply]
            have hSub := hCont (Pi.single ⟨r₀, hr₀⟩ 1) (r₀ + 1)
              (tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)]) B₁ hOK₁.1 hGood₁ (by omega) hResEq.symm
              hAgree0
            rw [hEvalS, hMap₁] at hSub
            exact (mul_le_mul_of_nonneg_left hSub bot_le).trans
              (mul_le_mul_of_nonneg_right hInvLe bot_le)
          · have hMemG : g ∈ (mapTbl B₀ tbl₀).map Prod.snd := by
              by_contra hnm; exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hnm⟩)
            obtain ⟨⟨w₀, g₀⟩, hwg, rfl⟩ := List.mem_map.mp hMemG
            obtain ⟨p₀, hp₀, hp₀Eq⟩ := List.mem_map.mp hwg
            have hg₀ : evalZ4Vec B₀ p₀.2 = g₀ := congrArg Prod.snd hp₀Eq
            have hzero : ∀ B' ∈ agreeSet B₁ (r₀ + 1),
                (FId (Pi.single ⟨r₀, hr₀⟩ 1)
                  (r₀ + 1, tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)])).toOuterMeasure
                  {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} = 0 := fun B' hB' => by
              rw [PMF.toOuterMeasure_apply]
              refine (tsum_congr fun x => ?_).trans tsum_zero
              by_cases hm : x ∈ (FId (Pi.single ⟨r₀, hr₀⟩ 1)
                  (r₀ + 1, tbl₀ ++ [(lbl, Pi.single ⟨r₀, hr₀⟩ 1)])).support
              · refine Set.indicator_of_notMem (fun hx => ?_) _
                have hIn1 : p₀ ∈ x.2.2 := hMono x hm p₀ (List.mem_append_left _ hp₀)
                have hIn2 : (lbl, Pi.single ⟨r₀, hr₀⟩ 1) ∈ x.2.2 :=
                  hMono x hm _ (List.mem_append_right _ (List.mem_singleton_self _))
                have hne : p₀.2 ≠ Pi.single ⟨r₀, hr₀⟩ 1 := fun heq => by
                  have h0 := hOK₀.2 p₀ hp₀ ⟨r₀, hr₀⟩ le_rfl
                  rw [heq, Pi.single_eq_same] at h0
                  exact (by decide : (1 : ZMod 4) ≠ 0) h0
                have hAgB' : ∀ k : Fin R, k.val < r₀ → B' k = B₀ k := fun k hk =>
                  ((Finset.mem_filter.mp hB').2 k (by omega)).trans (hAgree0 k hk)
                have hEqEval : evalZ4Vec B' p₀.2 = evalZ4Vec B' (Pi.single ⟨r₀, hr₀⟩ 1) := by
                  rw [evalZ4Vec_congr_lt hAgB' (hOK₀.2 p₀ hp₀), hg₀, evalZ4Vec_single,
                    (Finset.mem_filter.mp hB').2 ⟨r₀, hr₀⟩ (Nat.lt_succ_self r₀)]
                  simp [B₁]
                exact hx.2 p₀ hIn1 (lbl, Pi.single ⟨r₀, hr₀⟩ 1) hIn2 hne hEqEval
              · rw [PMF.mem_support_iff, not_not] at hm
                by_cases hx : x ∈ {y : α × ℕ × List (Fin N × (Fin R → ZMod 4)) |
                    y.1 ∈ S ∧ GoodZ4Tape B' y.2.2}
                · rw [Set.indicator_of_mem hx, hm]
                · exact Set.indicator_of_notMem hx _
            rw [Finset.sum_eq_zero hzero, mul_zero, mul_zero]; exact bot_le
      have hMonoFull : ∀ (u' : Fin N) (c' : Fin R → ZMod 4)
          (st' : ℕ × List (Fin N × (Fin R → ZMod 4)))
          (x : α × ℕ × List (Fin N × (Fin R → ZMod 4))),
          IdealZ4OK st'.1 st'.2 → st'.1 + 2 * n + 1 ≤ R → st'.2.length + 3 * n + 2 ≤ N →
          (∀ k : Fin R, st'.1 ≤ k.val → c' k = 0) →
          x ∈ ((let y := resolveLabelIdeal u' st'
            resolveVecIdeal (c' + y.1) y.2).bind fun z =>
              ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) (cont z.1) z.2).support →
          ∀ p ∈ st'.2, p ∈ x.2.2 := by
        intro u' c' ⟨r₁, tbl₁⟩ x hOK₁ hr₁ hlen₁ hc' hm p hp
        rw [PMF.mem_support_bind_iff] at hm
        obtain ⟨⟨w, r₃, tbl₃⟩, h1, h2⟩ := hm
        have hR2 := resolveLabelIdeal_ok u' hOK₁ (by omega)
        set y := resolveLabelIdeal u' (r₁, tbl₁)
        have hSum0 : ∀ k : Fin R, y.2.1 ≤ k.val → (c' + y.1) k = 0 := fun k hk => by
          rw [Pi.add_apply, hc' k (by omega), hR2.2.2.2.2.2 k hk, add_zero]
        have hR3 := resolveVecIdeal_ok hR2.1 hSum0 (by omega) h1
        have hihS := idealZ4_support_ok (cont w) (hcont w) r₃ tbl₃ hR3.1 (by omega) (by omega)
          x.1 x.2.1 x.2.2 h2
        exact hihS.2.2.2.2 p (hR3.2.2.2 p (hR2.2.2.2.2.1 p hp))
      have hMonoVec : ∀ (c' : Fin R → ZMod 4) (st' : ℕ × List (Fin N × (Fin R → ZMod 4)))
          (x : α × ℕ × List (Fin N × (Fin R → ZMod 4))),
          IdealZ4OK st'.1 st'.2 → st'.1 + 2 * n ≤ R → st'.2.length + 3 * n + 1 ≤ N →
          (∀ k : Fin R, st'.1 ≤ k.val → c' k = 0) →
          x ∈ ((resolveVecIdeal c' st').bind fun z =>
            ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) (cont z.1) z.2).support →
          ∀ p ∈ st'.2, p ∈ x.2.2 := by
        intro c' ⟨r₂, tbl₂⟩ x hOK₂ hr₂ hlen₂ hc' hm p hp
        rw [PMF.mem_support_bind_iff] at hm
        obtain ⟨⟨w, r₃, tbl₃⟩, h1, h2⟩ := hm
        have hR3 := resolveVecIdeal_ok hOK₂ hc' (by omega) h1
        have hihS := idealZ4_support_ok (cont w) (hcont w) r₃ tbl₃ hR3.1 (by omega) (by omega)
          x.1 x.2.1 x.2.2 h2
        exact hihS.2.2.2.2 p (hR3.2.2.2 p hp)
      have hRes1OK := resolveLabelIdeal_ok u hOK (by omega)
      simp only [PMF.bind_bind]
      refine hStepLabel u r tbl B hOK hGood (by omega) (by omega)
        (fun c₁ st₁ =>
          (let x₂ := resolveLabelIdeal v st₁
           resolveVecIdeal (c₁ + x₂.1) x₂.2).bind fun z =>
            ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) (cont z.1) z.2)
        (fun g₁ tbl₁ =>
          (resolveLabelLazy v tbl₁).bind fun x₂ =>
            (resolveElemLazy (g₁ * x₂.1) x₂.2).bind fun z =>
              ProbOracleComp.runWith (lazyBijHandler G) (cont z.1) z.2)
        (fun x hm p hp =>
          hMonoFull v _ _ x hRes1OK.1 (by omega) (by omega) hRes1OK.2.2.2.2.2 hm p hp)
        ?_
      intro c₁ r₁ tbl₁ B₁ hOK₁ hGood₁ _ hEq1 _
      have hr₁Le : r₁ ≤ r + 1 := by rw [← hEq1] at hRes1OK; exact hRes1OK.2.2.1
      have hlen₁Le : tbl₁.length ≤ tbl.length + 1 := by
        rw [← hEq1] at hRes1OK; exact hRes1OK.2.2.2.1
      have hc₁0 : ∀ k : Fin R, r₁ ≤ k.val → c₁ k = 0 := by
        rw [← hEq1] at hRes1OK; exact hRes1OK.2.2.2.2.2
      have hRes2OK := resolveLabelIdeal_ok v hOK₁ (by omega)
      refine hStepLabel v r₁ tbl₁ B₁ hOK₁ hGood₁ (by omega) (by omega)
        (fun c₂ st₂ =>
          (resolveVecIdeal (c₁ + c₂) st₂).bind fun z =>
            ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) (cont z.1) z.2)
        (fun g₂ tbl₂ =>
          (resolveElemLazy (evalZ4Vec B₁ c₁ * g₂) tbl₂).bind fun z =>
            ProbOracleComp.runWith (lazyBijHandler G) (cont z.1) z.2)
        (fun x hm p hp => by
          have hSum0 : ∀ k : Fin R, (resolveLabelIdeal v (r₁, tbl₁)).2.1 ≤ k.val →
              (c₁ + (resolveLabelIdeal v (r₁, tbl₁)).1) k = 0 := fun k hk => by
            rw [Pi.add_apply, hc₁0 k (by omega), hRes2OK.2.2.2.2.2 k hk, add_zero]
          exact hMonoVec _ _ x hRes2OK.1 (by omega) (by omega) hSum0 hm p hp)
        ?_
      intro c₂ r₂ tbl₂ B₂ hOK₂ hGood₂ _ hEq2 hAgree12
      have hr12 : r₁ ≤ r₂ := by rw [← hEq2] at hRes2OK; exact hRes2OK.2.1
      have hr₂Le : r₂ ≤ r₁ + 1 := by rw [← hEq2] at hRes2OK; exact hRes2OK.2.2.1
      have hlen₂Le : tbl₂.length ≤ tbl₁.length + 1 := by
        rw [← hEq2] at hRes2OK; exact hRes2OK.2.2.2.1
      have hc₂0 : ∀ k : Fin R, r₂ ≤ k.val → c₂ k = 0 := by
        rw [← hEq2] at hRes2OK; exact hRes2OK.2.2.2.2.2
      have hSum0 : ∀ k : Fin R, r₂ ≤ k.val → (c₁ + c₂) k = 0 := fun k hk => by
        rw [Pi.add_apply, hc₁0 k (by omega), hc₂0 k hk, add_zero]
      have hEval12 : evalZ4Vec B₁ c₁ * evalZ4Vec B₂ c₂ = evalZ4Vec B₂ (c₁ + c₂) := by
        rw [← evalZ4Vec_congr_lt hAgree12 hc₁0, evalZ4Vec_add h4]
      rw [hEval12]
      -- Step 3: `resolveVecIdeal (c₁ + c₂)` vs `resolveElemLazy (evalZ4Vec B₂ (c₁ + c₂))`.
      have hVmap₂ : ValidTbl (mapTbl B₂ tbl₂) := validTbl_mapTbl B₂ hOK₂.1 hGood₂
      set c₃ := c₁ + c₂
      unfold resolveVecIdeal; rw [resolveElemLazy_eq]
      cases hG : lookupG c₃ tbl₂ with
      | some w =>
        have hmem : (w, c₃) ∈ tbl₂ := (lookupG_eq_some_iff hOK₂.1.2).mp hG
        have hmemM : (w, evalZ4Vec B₂ c₃) ∈ mapTbl B₂ tbl₂ :=
          List.mem_map.mpr ⟨(w, c₃), hmem, rfl⟩
        have hGM : lookupG (evalZ4Vec B₂ c₃) (mapTbl B₂ tbl₂) = some w :=
          (lookupG_eq_some_iff hVmap₂.2).mpr hmemM
        rw [hGM]
        simp only [PMF.pure_bind]
        exact ih w r₂ tbl₂ B₂ hOK₂ hGood₂ (by omega) (by omega)
      | none =>
        have hc₃Not : c₃ ∉ tbl₂.map Prod.snd := lookupG_eq_none_iff.mp hG
        have hUL : (unseenL tbl₂).Nonempty :=
          Finset.card_pos.mp (by rw [card_unseenL hOK₂.1.1]; omega)
        have hULEq : unseenL (mapTbl B₂ tbl₂) = unseenL tbl₂ := by
          ext w; simp [unseenL_eq_filter, mapTbl, Function.comp_def]
        cases hGM : lookupG (evalZ4Vec B₂ c₃) (mapTbl B₂ tbl₂) with
        | some w₀ =>
          -- `evalZ4Vec B₂ c₃` collides with an existing entry `(w₀, c₀) ∈ tbl₂` (`c₀ ≠ c₃`),
          -- so EVERY `B' ∈ agreeSet B₂ r₂` violates `GoodZ4Tape` after appending `(w, c₃)`.
          have hmemM : (w₀, evalZ4Vec B₂ c₃) ∈ mapTbl B₂ tbl₂ :=
            (lookupG_eq_some_iff hVmap₂.2).mp hGM
          obtain ⟨p₀, hp₀, hp₀Eq⟩ := List.mem_map.mp hmemM
          have hc₀Eq : evalZ4Vec B₂ p₀.2 = evalZ4Vec B₂ c₃ := congrArg Prod.snd hp₀Eq
          have hc₀Ne : p₀.2 ≠ c₃ := fun heq => hc₃Not (List.mem_map.mpr ⟨p₀, hp₀, heq⟩)
          have hzero : ∀ B' ∈ agreeSet B₂ r₂,
              (((if h : (unseenL tbl₂).Nonempty then
                  (Probability.PMF.uniformOfFinset (unseenL tbl₂) h).map fun w =>
                    (w, r₂, tbl₂ ++ [(w, c₃)])
                else PMF.pure (0, r₂, tbl₂)).bind fun z =>
                  ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R))
                    (cont z.1) z.2).toOuterMeasure {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2}) = 0 := by
            intro B' hB'
            simp only [hUL, ↓reduceDIte, PMF.bind_map]
            rw [hBindMeas]
            refine (tsum_congr fun w => ?_).trans tsum_zero
            by_cases hw : w ∈ unseenL tbl₂
            · have hOK₃ : IdealZ4OK r₂ (tbl₂ ++ [(w, c₃)]) := by
                refine ⟨validTbl_append hOK₂.1 (Finset.mem_filter.mp hw).2 hc₃Not,
                  fun p hp k hk => ?_⟩
                rcases List.mem_append.mp hp with hp' | hp'
                · exact hOK₂.2 p hp' k hk
                · rw [List.mem_singleton.mp hp']; exact hSum0 k hk
              have hm0 : (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R)) (cont w)
                  (r₂, tbl₂ ++ [(w, c₃)])).toOuterMeasure
                  {x | x.1 ∈ S ∧ GoodZ4Tape B' x.2.2} = 0 := by
                rw [PMF.toOuterMeasure_apply]
                refine (tsum_congr fun x => ?_).trans tsum_zero
                by_cases hm : x ∈ (ProbOracleComp.runWith (idealZ4Handler (N := N) (R := R))
                    (cont w) (r₂, tbl₂ ++ [(w, c₃)])).support
                · refine Set.indicator_of_notMem (fun hx => ?_) _
                  have hSup := idealZ4_support_ok (cont w) (hcont w) r₂ (tbl₂ ++ [(w, c₃)])
                    hOK₃ (by omega) (by simp; omega) x.1 x.2.1 x.2.2 hm
                  have hIn1 : p₀ ∈ x.2.2 := hSup.2.2.2.2 p₀ (List.mem_append_left _ hp₀)
                  have hIn2 : (w, c₃) ∈ x.2.2 :=
                    hSup.2.2.2.2 (w, c₃) (List.mem_append_right _ (List.mem_singleton_self _))
                  have hAg := (Finset.mem_filter.mp hB').2
                  have hEqE : evalZ4Vec B' p₀.2 = evalZ4Vec B' c₃ := by
                    rw [evalZ4Vec_congr_lt hAg (hOK₂.2 p₀ hp₀),
                      evalZ4Vec_congr_lt hAg hSum0, hc₀Eq]
                  exact hx.2 p₀ hIn1 (w, c₃) hIn2 hc₀Ne hEqE
                · rw [PMF.mem_support_iff, not_not] at hm
                  by_cases hx : x ∈ {y : α × ℕ × List (Fin N × (Fin R → ZMod 4)) |
                      y.1 ∈ S ∧ GoodZ4Tape B' y.2.2}
                  · rw [Set.indicator_of_mem hx, hm]
                  · exact Set.indicator_of_notMem hx _
              simp [Function.comp_apply, hm0]
            · simp [Probability.PMF.uniformOfFinset_apply, hw]
          rw [Finset.sum_eq_zero hzero, mul_zero]; exact bot_le
        | none =>
          have hULM : (unseenL (mapTbl B₂ tbl₂)).Nonempty := hULEq.symm ▸ hUL
          have hg₃Not : evalZ4Vec B₂ c₃ ∉ (mapTbl B₂ tbl₂).map Prod.snd :=
            lookupG_eq_none_iff.mp hGM
          simp only [hUL, hULM, ↓reduceDIte, PMF.bind_map, PMF.map_bind]
          simp_rw [hBindMeas, tsum_fintype]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : w ∈ unseenL tbl₂
          · have hOK₃ : IdealZ4OK r₂ (tbl₂ ++ [(w, c₃)]) := by
              refine ⟨validTbl_append hOK₂.1 (Finset.mem_filter.mp hw).2 hc₃Not,
                fun p hp k hk => ?_⟩
              rcases List.mem_append.mp hp with hp' | hp'
              · exact hOK₂.2 p hp' k hk
              · rw [List.mem_singleton.mp hp']; exact hSum0 k hk
            have hGood₃ : GoodZ4Tape B₂ (tbl₂ ++ [(w, c₃)]) := by
              intro p₁ hp₁ p₂ hp₂ hne heq
              rcases List.mem_append.mp hp₁ with hp₁' | hp₁' <;>
                rcases List.mem_append.mp hp₂ with hp₂' | hp₂'
              · exact hGood₂ p₁ hp₁' p₂ hp₂' hne heq
              · rw [List.mem_singleton.mp hp₂'] at heq
                exact hg₃Not (List.mem_map.mpr ⟨(p₁.1, evalZ4Vec B₂ p₁.2),
                  List.mem_map.mpr ⟨p₁, hp₁', rfl⟩, heq⟩)
              · rw [List.mem_singleton.mp hp₁'] at heq
                exact hg₃Not (List.mem_map.mpr ⟨(p₂.1, evalZ4Vec B₂ p₂.2),
                  List.mem_map.mpr ⟨p₂, hp₂', rfl⟩, heq.symm⟩)
              · rw [List.mem_singleton.mp hp₁', List.mem_singleton.mp hp₂'] at hne
                exact hne rfl
            have hMap₃ : mapTbl B₂ (tbl₂ ++ [(w, c₃)]) =
                mapTbl B₂ tbl₂ ++ [(w, evalZ4Vec B₂ c₃)] := by
              simp [mapTbl]
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ENNReal)⁻¹ ^ (R - r₂)), mul_assoc]
            simp only [Probability.PMF.uniformOfFinset_apply, hw, ↓reduceIte, hULEq,
              Function.comp_apply]
            have hSub := ih w r₂ (tbl₂ ++ [(w, c₃)]) B₂ hOK₃ hGood₃ (by omega) (by simp; omega)
            rw [hMap₃] at hSub
            exact mul_le_mul_of_nonneg_left hSub bot_le
          · have hwM : w ∉ unseenL (mapTbl B₂ tbl₂) := fun h => hw (hULEq ▸ h)
            simp [Probability.PMF.uniformOfFinset_apply, hw, hwM]

/-! ### Collision Bound for `evalZ4Vec` and Total Variation Coupling -/

private theorem card_z4_collision_le {G : Type} [Fintype G] [DecidableEq G] [CommGroup G]
    {N K R : ℕ} (hCard : Fintype.card G = N) (h4 : ∀ x : G, x ^ 4 = 1)
    (hSq : (Finset.univ.filter fun x : G => x ^ 2 = 1).card ≤ K)
    (c₁ c₂ : Fin R → ZMod 4) (hne : c₁ ≠ c₂) :
    (Finset.univ.filter fun B : Fin R → G => evalZ4Vec B c₁ = evalZ4Vec B c₂).card * N ≤
      K * Fintype.card (Fin R → G) := by
  have h1K : 1 ≤ K := le_trans (Finset.card_pos.mpr ⟨1, by simp⟩) hSq
  have hex : ∃ k0 : Fin R, (c₁ - c₂) k0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext k
    exact sub_eq_zero.mp (hall k)
  obtain ⟨k0, hk0⟩ := hex
  set w : Fin R → ZMod 4 := c₁ - c₂
  let Rest := {k : Fin R // k ≠ k0}
  let split : (Fin R → G) ≃ G × (Rest → G) :=
    { toFun := fun B => (B k0, fun j => B j.1)
      invFun := fun p k => if h : k = k0 then p.1 else p.2 ⟨k, h⟩
      left_inv := fun B => by funext k; dsimp only; by_cases h : k = k0 <;> simp [h]
      right_inv := fun ⟨x, f⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [j.2] }
  have hDiffEq : ∀ B : Fin R → G,
      evalZ4Vec B c₁ = evalZ4Vec B c₂ ↔ evalZ4Vec B w = 1 := fun B => by
    have hadd : c₁ = w + c₂ := (sub_add_cancel c₁ c₂).symm
    conv_lhs => rw [hadd, evalZ4Vec_add h4]
    exact ⟨fun h => mul_right_cancel (h.trans (one_mul _).symm), fun h => by rw [h, one_mul]⟩
  have hFactor : ∀ B : Fin R → G,
      evalZ4Vec B w = (B k0) ^ (w k0).val *
        ∏ k ∈ Finset.univ.erase k0, (B k) ^ (w k).val := fun B =>
    (Finset.mul_prod_erase Finset.univ (fun k => (B k) ^ (w k).val) (Finset.mem_univ k0)).symm
  have hFiberLe : ∀ f : Rest → G,
      (Finset.univ.filter fun x : G =>
        x ^ (w k0).val *
          ∏ k ∈ Finset.univ.erase k0, (split.symm (x, f) k) ^ (w k).val = 1).card ≤ K := by
    intro f
    set rhs : G := (∏ k ∈ Finset.univ.erase k0,
      (if h : k = k0 then (1 : G) else f ⟨k, h⟩) ^ (w k).val)⁻¹
    have hEqSet : (Finset.univ.filter fun x : G =>
        x ^ (w k0).val *
          ∏ k ∈ Finset.univ.erase k0, (split.symm (x, f) k) ^ (w k).val = 1) =
        Finset.univ.filter fun x : G => x ^ (w k0).val = rhs := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hprodEq : ∏ k ∈ Finset.univ.erase k0, (split.symm (x, f) k) ^ (w k).val =
          ∏ k ∈ Finset.univ.erase k0, (if h : k = k0 then (1 : G) else f ⟨k, h⟩) ^ (w k).val := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne' : k ≠ k0 := (Finset.mem_erase.mp hk).1
        simp [split, hne']
      rw [hprodEq, mul_eq_one_iff_eq_inv]
    rw [hEqSet]
    have hval : (w k0).val = 1 ∨ (w k0).val = 2 ∨ (w k0).val = 3 := by
      have hlt := ZMod.val_lt (w k0)
      have hnz : (w k0).val ≠ 0 := fun hz => hk0 ((ZMod.val_eq_zero _).mp hz)
      omega
    rcases hval with hv | hv | hv
    · rw [hv]
      have hsub : (Finset.univ.filter fun x : G => x ^ 1 = rhs) ⊆ {rhs} := fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one] at hx
        exact Finset.mem_singleton.mpr hx
      exact (Finset.card_le_card hsub).trans (by simp [h1K])
    · rw [hv]
      by_cases hex2 : ∃ x₀ : G, x₀ ^ 2 = rhs
      · obtain ⟨x₀, hx₀⟩ := hex2
        have hle : (Finset.univ.filter fun x : G => x ^ 2 = rhs).card ≤
            (Finset.univ.filter fun y : G => y ^ 2 = 1).card := by
          refine Finset.card_le_card_of_injOn (fun x => x * x₀⁻¹) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [mul_pow, inv_pow, hx, hx₀, mul_inv_cancel]
          · intro x₁ _ x₂ _ hEq; exact mul_right_cancel hEq
        exact hle.trans hSq
      · push Not at hex2
        have hemp : (Finset.univ.filter fun x : G => x ^ 2 = rhs) = ∅ := by
          ext x; simp [hex2 x]
        rw [hemp, Finset.card_empty]; exact Nat.zero_le K
    · rw [hv]
      have hsub : (Finset.univ.filter fun x : G => x ^ 3 = rhs) ⊆ {rhs⁻¹} := fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxinv : x ^ 3 * x = 1 := by rw [← pow_succ]; exact h4 x
        have hxeq : x = rhs⁻¹ := by
          rw [hx] at hxinv
          exact eq_inv_of_mul_eq_one_right hxinv
        exact Finset.mem_singleton.mpr hxeq
      exact (Finset.card_le_card hsub).trans (by simp [h1K])
  have hBij : (Finset.univ.filter fun B : Fin R → G => evalZ4Vec B c₁ = evalZ4Vec B c₂).card ≤
      K * Fintype.card (Rest → G) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun B => (split B).2)
      (t := (Finset.univ : Finset (Rest → G))) (fun _ _ => Finset.mem_univ _)]
    calc ∑ f : Rest → G,
          ((Finset.univ.filter fun B : Fin R → G => evalZ4Vec B c₁ = evalZ4Vec B c₂).filter
            fun B => (split B).2 = f).card
        ≤ ∑ _f : Rest → G, K := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hcardEq : ((Finset.univ.filter fun B : Fin R → G =>
              evalZ4Vec B c₁ = evalZ4Vec B c₂).filter fun B => (split B).2 = f).card =
              (Finset.univ.filter fun x : G =>
                x ^ (w k0).val *
                  ∏ k ∈ Finset.univ.erase k0, (split.symm (x, f) k) ^ (w k).val = 1).card := by
            refine Finset.card_bij (fun B _ => B k0) ?_ ?_ ?_
            · intro B hB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
              have hBsp : split.symm (B k0, f) = B := by
                rw [← hB.2]; exact split.symm_apply_apply B
              rw [hBsp, ← hFactor B, ← hDiffEq B]; exact hB.1
            · intro B₁ h₁ B₂ h₂ hEq
              have h1 := (Finset.mem_filter.mp h₁).2
              have h2 := (Finset.mem_filter.mp h₂).2
              have hsp : split B₁ = split B₂ := Prod.ext hEq (h1.trans h2.symm)
              exact split.injective hsp
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              refine ⟨split.symm (x, f), ?_, by simp [split]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨(hDiffEq _).mpr ?_, by funext j; simp [split, j.2]⟩
              rw [hFactor]; simpa [split] using hx
          rw [hcardEq]; exact hFiberLe f
      _ = K * Fintype.card (Rest → G) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  calc (Finset.univ.filter fun B : Fin R → G => evalZ4Vec B c₁ = evalZ4Vec B c₂).card * N
      ≤ (K * Fintype.card (Rest → G)) * N := Nat.mul_le_mul_right N hBij
    _ = K * (Fintype.card G * Fintype.card (Rest → G)) := by rw [hCard]; ring
    _ = K * Fintype.card (Fin R → G) := by rw [Fintype.card_congr split, Fintype.card_prod]

private theorem prob_badZ4Tape_le {N K R Q : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    [CommGroup G] [Nonempty G] (hCard : Fintype.card G = N) (h4 : ∀ x : G, x ^ 4 = 1)
    (hSq : (Finset.univ.filter fun x : G => x ^ 2 = 1).card ≤ K)
    (tbl : List (Fin N × (Fin R → ZMod 4))) (hLen : tbl.length ≤ 3 * Q) :
    (Probability.PMF.uniformOfFintype (Fin R → G)).toOuterMeasure
      {B | ¬ GoodZ4Tape B tbl} ≤ ((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal) := by
  classical
  set U := (Finset.univ : Finset (Fin R → G))
  have hBadSub : (U.filter fun B => ¬ GoodZ4Tape B tbl) ⊆
      (Finset.range tbl.length ×ˢ Finset.range tbl.length).biUnion fun p =>
        if hp : p.1 < p.2 ∧ p.1 < tbl.length ∧ p.2 < tbl.length then
          if (tbl[p.1]'(hp.2.1)).2 ≠ (tbl[p.2]'(hp.2.2)).2 then
            U.filter fun B =>
              evalZ4Vec B (tbl[p.1]'(hp.2.1)).2 = evalZ4Vec B (tbl[p.2]'(hp.2.2)).2
          else ∅
        else ∅ := by
    intro B hB
    have hnot := (Finset.mem_filter.mp hB).2
    unfold GoodZ4Tape at hnot; push Not at hnot
    obtain ⟨p, hp, q, hq, hpq, heq⟩ := hnot
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hij : i ≠ j := fun h => hpq (by subst h; rfl)
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, ?_⟩
      simp only [hlt, hi, hj, and_self, ↓reduceDIte]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      · exact absurd hpq hc
    · refine ⟨(j, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, ?_⟩
      simp only [hgt, hi, hj, and_self, ↓reduceDIte]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      · exact absurd (Ne.symm hpq) hc
  have hCardMul : (U.filter fun B => ¬ GoodZ4Tape B tbl).card * N ≤
      (9 * Q ^ 2 * K) * Fintype.card (Fin R → G) := by
    have h1 : (U.filter fun B => ¬ GoodZ4Tape B tbl).card ≤
        ∑ p ∈ Finset.range tbl.length ×ˢ Finset.range tbl.length,
          (if hp : p.1 < p.2 ∧ p.1 < tbl.length ∧ p.2 < tbl.length then
            if (tbl[p.1]'(hp.2.1)).2 ≠ (tbl[p.2]'(hp.2.2)).2 then
              (U.filter fun B =>
                evalZ4Vec B (tbl[p.1]'(hp.2.1)).2 = evalZ4Vec B (tbl[p.2]'(hp.2.2)).2).card
            else 0
          else 0) := by
      refine (Finset.card_le_card hBadSub).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs <;> simp
    have h2 := Nat.mul_le_mul_right N h1
    rw [Finset.sum_mul] at h2
    refine h2.trans ?_
    calc ∑ p ∈ Finset.range tbl.length ×ˢ Finset.range tbl.length,
          (if hp : p.1 < p.2 ∧ p.1 < tbl.length ∧ p.2 < tbl.length then
            if (tbl[p.1]'(hp.2.1)).2 ≠ (tbl[p.2]'(hp.2.2)).2 then
              (U.filter fun B =>
                evalZ4Vec B (tbl[p.1]'(hp.2.1)).2 = evalZ4Vec B (tbl[p.2]'(hp.2.2)).2).card
            else 0
          else 0) * N
        ≤ ∑ _p ∈ Finset.range tbl.length ×ˢ Finset.range tbl.length,
            K * Fintype.card (Fin R → G) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp hne
          · exact card_z4_collision_le hCard h4 hSq _ _ hne
          · simp
          · simp
      _ = (tbl.length * tbl.length) * (K * Fintype.card (Fin R → G)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ (9 * Q ^ 2) * (K * Fintype.card (Fin R → G)) := by
          have hsq : tbl.length * tbl.length ≤ 9 * Q ^ 2 := by nlinarith
          exact Nat.mul_le_mul_right _ hsq
      _ = (9 * Q ^ 2 * K) * Fintype.card (Fin R → G) := by ring
  rw [PMF.toOuterMeasure_apply_fintype]
  have hSum : (∑ B : Fin R → G,
      ({B : Fin R → G | ¬ GoodZ4Tape B tbl}).indicator
        (Probability.PMF.uniformOfFintype (Fin R → G)) B) =
      ((U.filter fun B => ¬ GoodZ4Tape B tbl).card : ENNReal) /
        (Fintype.card (Fin R → G) : ENNReal) := by
    have hEq : ∀ B : Fin R → G,
        ({B : Fin R → G | ¬ GoodZ4Tape B tbl}).indicator
          (Probability.PMF.uniformOfFintype (Fin R → G)) B =
        if ¬ GoodZ4Tape B tbl then (Fintype.card (Fin R → G) : ENNReal)⁻¹ else 0 := fun B => by
      by_cases h : GoodZ4Tape B tbl
      · simp [Set.indicator_of_notMem, h]
      · rw [Set.indicator_of_mem h, Probability.PMF.uniformOfFintype_apply]; simp [h]
    rw [Finset.sum_congr rfl fun B _ => hEq B, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hSum]
  have hNpos : (N : ENNReal) ≠ 0 := by
    have : 0 < N := hCard ▸ Fintype.card_pos
    exact Nat.cast_ne_zero.mpr (ne_of_gt this)
  have hCpos : (Fintype.card (Fin R → G) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hCpos) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl hNpos) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hCardMul

private theorem pmf_toOuterMeasure_add_compl_fs {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have h : ∀ x : α, S.indicator p x + Sᶜ.indicator p x = p x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [tsum_congr h, PMF.tsum_coe]

private theorem avgBijection_dist_ideal_le {N K Q : ℕ} [NeZero N] (G : Type) [Fintype G]
    [DecidableEq G] [CommGroup G] [Nonempty (G ≃ Fin N)] (hCard : Fintype.card G = N)
    (h4 : ∀ x : G, x ^ 4 = 1) (hSq : (Finset.univ.filter fun x : G => x ^ 2 = 1).card ≤ K)
    (h3Q : 3 * Q ≤ N) {α : Type} (P : ProbOracleComp (fsSpec N) α)
    (hQ : ProbOracleComp.IsQueryBounded P Q) (a : α) :
    |(((Probability.PMF.uniformOfFintype (G ≃ Fin N)).bind
        (fun e => fsEval P (transportOp (fun x y : G => x * y) e))) a).toReal -
      (idealZ4Eval (N := N) (R := 2 * Q) P a).toReal| ≤
      ((9 * Q ^ 2 * K : ℕ) : ℝ) / (N : ℝ) := by
  classical
  have hMeas : ∀ S : Set α,
      (idealZ4Eval (N := N) (R := 2 * Q) P).toOuterMeasure S ≤
        ((ProbOracleComp.runWith (lazyBijHandler G) P []).map Prod.fst).toOuterMeasure S +
          ((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal) := by
    intro S
    set μId := ProbOracleComp.runWith (idealZ4Handler (N := N) (R := 2 * Q)) P (0, [])
    set μU := Probability.PMF.uniformOfFintype (Fin (2 * Q) → G)
    have hIdS : (idealZ4Eval (N := N) (R := 2 * Q) P).toOuterMeasure S =
        ∑' x : α × ℕ × List (Fin N × (Fin (2 * Q) → ZMod 4)),
          if x.1 ∈ S then μId x else 0 := by
      rw [idealZ4Eval, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun x => ?_
      by_cases hS : x.1 ∈ S
      · rw [Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' S from hS)]; simp [hS, μId]
      · rw [Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' S from hS)]; simp [hS]
    have hSplit : (idealZ4Eval (N := N) (R := 2 * Q) P).toOuterMeasure S ≤
        (∑' x, (if x.1 ∈ S then μId x else 0) * μU.toOuterMeasure {B | GoodZ4Tape B x.2.2}) +
        (∑' x, (if x.1 ∈ S then μId x else 0) * μU.toOuterMeasure {B | ¬ GoodZ4Tape B x.2.2}) := by
      rw [hIdS, ← tsum_add]
      refine le_of_eq (tsum_congr fun x => ?_)
      have hC : μU.toOuterMeasure {B | GoodZ4Tape B x.2.2} +
          μU.toOuterMeasure {B | ¬ GoodZ4Tape B x.2.2} = 1 :=
        pmf_toOuterMeasure_add_compl_fs μU {B | GoodZ4Tape B x.2.2}
      rw [← mul_add, hC, mul_one]
    refine hSplit.trans (add_le_add ?_ ?_)
    · have hCardPow : (Fintype.card (Fin (2 * Q) → G) : ENNReal)⁻¹ =
          (N : ENNReal)⁻¹ ^ (2 * Q) := by
        rw [Fintype.card_fun, Fintype.card_fin, hCard, Nat.cast_pow, ENNReal.inv_pow]
      have hSwap : (∑' x, (if x.1 ∈ S then μId x else 0) *
            μU.toOuterMeasure {B | GoodZ4Tape B x.2.2}) =
          ((N : ENNReal)⁻¹ ^ (2 * Q)) * ∑ B : Fin (2 * Q) → G,
            μId.toOuterMeasure {x | x.1 ∈ S ∧ GoodZ4Tape B x.2.2} := by
        have hTerm : ∀ x : α × ℕ × List (Fin N × (Fin (2 * Q) → ZMod 4)),
            (if x.1 ∈ S then μId x else 0) * μU.toOuterMeasure {B | GoodZ4Tape B x.2.2} =
            ∑' B : Fin (2 * Q) → G, ((N : ENNReal)⁻¹ ^ (2 * Q)) *
              ({y : α × ℕ × List (Fin N × (Fin (2 * Q) → ZMod 4)) |
                y.1 ∈ S ∧ GoodZ4Tape B y.2.2}).indicator μId x := fun x => by
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun B => ?_
          let E : Set (α × ℕ × List (Fin N × (Fin (2 * Q) → ZMod 4))) :=
            {y | y.1 ∈ S ∧ GoodZ4Tape B y.2.2}
          change _ = ((N : ENNReal)⁻¹ ^ (2 * Q)) * E.indicator μId x
          by_cases hG : GoodZ4Tape B x.2.2
          · rw [Set.indicator_of_mem (show B ∈ {B' | GoodZ4Tape B' x.2.2} from hG),
              Probability.PMF.uniformOfFintype_apply, hCardPow]
            by_cases hS : x.1 ∈ S
            · rw [Set.indicator_of_mem (show x ∈ E from ⟨hS, hG⟩)]; simp [hS, mul_comm]
            · rw [Set.indicator_of_notMem (show x ∉ E from fun h => hS h.1)]; simp [hS]
          · rw [Set.indicator_of_notMem (show B ∉ {B' | GoodZ4Tape B' x.2.2} from hG),
              Set.indicator_of_notMem (show x ∉ E from fun h => hG h.2), mul_zero, mul_zero]
        rw [tsum_congr hTerm, tsum_comm, tsum_fintype, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
      rw [hSwap]
      have h0 := idealZ4_good_le_lazyBij (N := N) (R := 2 * Q) G hCard h4 S P hQ 0 []
        (fun _ => 1) ⟨⟨List.nodup_nil, List.nodup_nil⟩, fun _ h => nomatch h⟩
        (fun _ h => nomatch h) (by omega) (by simp; omega)
      simpa [agreeSet_zero, mapTbl] using h0
    · calc ∑' x, (if x.1 ∈ S then μId x else 0) * μU.toOuterMeasure {B | ¬ GoodZ4Tape B x.2.2}
          ≤ ∑' x, μId x * (((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal)) := by
            refine tsum_le_tsum fun x => ?_
            by_cases hm : x ∈ μId.support
            · have hOK := idealZ4_support_ok (N := N) (R := 2 * Q) P hQ 0 []
                ⟨⟨List.nodup_nil, List.nodup_nil⟩, fun _ h => nomatch h⟩
                (by omega) (by simp; omega) x.1 x.2.1 x.2.2 hm
              have hBad := prob_badZ4Tape_le (R := 2 * Q) hCard h4 hSq x.2.2
                (by simpa using hOK.2.2.2.1)
              split_ifs
              · exact mul_le_mul_of_nonneg_left hBad bot_le
              · rw [zero_mul]; exact bot_le
            · rw [PMF.mem_support_iff, not_not] at hm; simp [hm]
        _ = (∑' x, μId x) * (((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal)) :=
            ENNReal.tsum_mul_right
        _ = ((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal) := by rw [PMF.tsum_coe, one_mul]
  rw [avgBijection_eq_lazyBij G hCard P]
  set μLz := (ProbOracleComp.runWith (lazyBijHandler G) P []).map Prod.fst
  set μIdE := idealZ4Eval (N := N) (R := 2 * Q) P
  have h1 := hMeas {a}
  have h2 := hMeas ({a}ᶜ)
  have hSingle : ∀ p : PMF α, p.toOuterMeasure {a} = p a := fun p => by
    rw [PMF.toOuterMeasure_apply]
    refine (tsum_congr fun x => ?_).trans (tsum_ite_eq a p)
    by_cases hx : x = a <;> simp [hx]
  rw [hSingle, hSingle] at h1
  have hTopErr : ((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hErrR : (((9 * Q ^ 2 * K : ℕ) : ENNReal) / (N : ENNReal)).toReal =
      ((9 * Q ^ 2 * K : ℕ) : ℝ) / (N : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hTopLz : μLz a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hTopId : μIdE a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hLow : (μIdE a).toReal ≤ (μLz a).toReal + ((9 * Q ^ 2 * K : ℕ) : ℝ) / (N : ℝ) := by
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTopLz, hTopErr⟩) h1
    rwa [ENNReal.toReal_add hTopLz hTopErr, hErrR] at hR
  have hCId := pmf_toOuterMeasure_add_compl_fs μIdE {a}
  have hCLz := pmf_toOuterMeasure_add_compl_fs μLz {a}
  rw [hSingle] at hCId hCLz
  have hTopCId : μIdE.toOuterMeasure ({a}ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hCId]; exact le_add_self)
  have hTopCLz : μLz.toOuterMeasure ({a}ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hCLz]; exact le_add_self)
  have hCIdR : (μIdE a).toReal + (μIdE.toOuterMeasure ({a}ᶜ)).toReal = 1 := by
    have h := congrArg ENNReal.toReal hCId
    rwa [ENNReal.toReal_add hTopId hTopCId, ENNReal.toReal_one] at h
  have hCLzR : (μLz a).toReal + (μLz.toOuterMeasure ({a}ᶜ)).toReal = 1 := by
    have h := congrArg ENNReal.toReal hCLz
    rwa [ENNReal.toReal_add hTopLz hTopCLz, ENNReal.toReal_one] at h
  have hComplLe : (μIdE.toOuterMeasure ({a}ᶜ)).toReal ≤
      (μLz.toOuterMeasure ({a}ᶜ)).toReal + ((9 * Q ^ 2 * K : ℕ) : ℝ) / (N : ℝ) := by
    have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTopCLz, hTopErr⟩) h2
    rwa [ENNReal.toReal_add hTopCLz hTopErr, hErrR] at hR
  rw [abs_le]; constructor <;> linarith

/-! ### `Lemma \ref{IsoKnown}`, `Theorem \ref{lb03}`, and Introduction Theorem 1.3 -/

/-- **`Lemma \ref{IsoKnown}` (`main.tex:548-550`)**: Any `Q`-query FS-model algorithm `T` on size
`4 ^ m` (`m ≥ 1`) that accepts every relabeling of `H₁ = ℤ_4^m` with probability `≥ 2 / 3` and
accepts every relabeling of `H₂ = ℤ_4^{m-1} × ℤ_2^2` with probability `≤ 1 / 3` satisfies
`2 ^ m ≤ 81 * Q ^ 2` (and hence `4 ^ m ≤ 6561 * Q ^ 4`, i.e., `Q = Ω(|G|^{1/4})`). -/
theorem lemma_isoKnown_fs {m : ℕ} (hm : 1 ≤ m) (T : FSTester (4 ^ m)) {Q : ℕ}
    (hQ : ProbOracleComp.IsQueryBounded T Q)
    (hH1 : ∀ e : Z4Pow m ≃ Fin (4 ^ m),
      2 / 3 ≤ fsAcceptProb T (transportOp (fun x y => x * y) e))
    (hH2 : ∀ e : Z4Z2 m ≃ Fin (4 ^ m),
      fsAcceptProb T (transportOp (fun x y => x * y) e) ≤ 1 / 3) :
    2 ^ m ≤ 81 * Q ^ 2 := by
  have : NeZero (4 ^ m) := ⟨by positivity⟩
  by_cases h3Q : 3 * Q ≤ 4 ^ m
  · have hAvgR : ∀ (G : Type) [Fintype G] [DecidableEq G] [CommGroup G]
        [Nonempty (G ≃ Fin (4 ^ m))],
        (((Probability.PMF.uniformOfFintype (G ≃ Fin (4 ^ m))).bind
          (fun e => fsEval T (transportOp (fun x y : G => x * y) e))) true).toReal =
          (∑ e : G ≃ Fin (4 ^ m), fsAcceptProb T (transportOp (fun x y : G => x * y) e)) /
            (Fintype.card (G ≃ Fin (4 ^ m)) : ℝ) := by
      intro G _ _ _ _
      rw [PMF.bind_apply, tsum_fintype]
      have hFin : ∀ e ∈ (Finset.univ : Finset (G ≃ Fin (4 ^ m))),
          Probability.PMF.uniformOfFintype (G ≃ Fin (4 ^ m)) e *
            fsEval T (transportOp (fun x y : G => x * y) e) true ≠ ⊤ := fun e _ =>
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      rw [ENNReal.toReal_sum hFin]
      have hTerm : ∀ e : G ≃ Fin (4 ^ m),
          (Probability.PMF.uniformOfFintype (G ≃ Fin (4 ^ m)) e *
            fsEval T (transportOp (fun x y : G => x * y) e) true).toReal =
          fsAcceptProb T (transportOp (fun x y : G => x * y) e) /
            (Fintype.card (G ≃ Fin (4 ^ m)) : ℝ) := fun e => by
        rw [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, fsAcceptProb_eq, inv_mul_eq_div]
      simp_rw [hTerm, ← Finset.sum_div]
    have : Nonempty (Z4Pow m ≃ Fin (4 ^ m)) := ⟨Fintype.equivFinOfCardEq (card_z4Pow m)⟩
    have : Nonempty (Z4Z2 m ≃ Fin (4 ^ m)) := ⟨Fintype.equivFinOfCardEq (card_z4Z2 hm)⟩
    have hAvg1 : 2 / 3 ≤
        (((Probability.PMF.uniformOfFintype (Z4Pow m ≃ Fin (4 ^ m))).bind
          (fun e => fsEval T (transportOp (fun x y : Z4Pow m => x * y) e))) true).toReal := by
      rw [hAvgR (Z4Pow m)]
      have hpos : (0 : ℝ) < (Fintype.card (Z4Pow m ≃ Fin (4 ^ m)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [le_div_iff₀ hpos]
      calc (2 / 3 : ℝ) * Fintype.card (Z4Pow m ≃ Fin (4 ^ m))
          = ∑ _e : Z4Pow m ≃ Fin (4 ^ m), (2 / 3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ e : Z4Pow m ≃ Fin (4 ^ m), fsAcceptProb T (transportOp (fun x y => x * y) e) :=
            Finset.sum_le_sum fun e _ => hH1 e
    have hAvg2 :
        (((Probability.PMF.uniformOfFintype (Z4Z2 m ≃ Fin (4 ^ m))).bind
          (fun e => fsEval T (transportOp (fun x y : Z4Z2 m => x * y) e))) true).toReal ≤
          1 / 3 := by
      rw [hAvgR (Z4Z2 m)]
      have hpos : (0 : ℝ) < (Fintype.card (Z4Z2 m ≃ Fin (4 ^ m)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_iff₀ hpos]
      calc ∑ e : Z4Z2 m ≃ Fin (4 ^ m), fsAcceptProb T (transportOp (fun x y => x * y) e)
          ≤ ∑ _e : Z4Z2 m ≃ Fin (4 ^ m), (1 / 3 : ℝ) := Finset.sum_le_sum fun e _ => hH2 e
        _ = (1 / 3 : ℝ) * Fintype.card (Z4Z2 m ≃ Fin (4 ^ m)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hD1 := avgBijection_dist_ideal_le (N := 4 ^ m) (K := 2 ^ m) (Q := Q) (Z4Pow m)
      (card_z4Pow m) z4Pow_pow_four (le_of_eq (card_sq_eq_one_z4Pow m)) h3Q T hQ true
    have hD2 := avgBijection_dist_ideal_le (N := 4 ^ m) (K := 2 ^ (m + 1)) (Q := Q) (Z4Z2 m)
      (card_z4Z2 hm) z4Z2_pow_four (le_of_eq (card_sq_eq_one_z4Z2 hm)) h3Q T hQ true
    rw [abs_le] at hD1 hD2
    have h4m : ((4 ^ m : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hErrSum : ((9 * Q ^ 2 * 2 ^ m : ℕ) : ℝ) / ((4 ^ m : ℕ) : ℝ) +
        ((9 * Q ^ 2 * 2 ^ (m + 1) : ℕ) : ℝ) / ((4 ^ m : ℕ) : ℝ) =
        27 * (Q : ℝ) ^ 2 / ((2 ^ m : ℕ) : ℝ) := by
      rw [h4m]; push_cast; rw [pow_succ]; field_simp; ring
    have hSep : (1 / 3 : ℝ) ≤ 27 * (Q : ℝ) ^ 2 / ((2 ^ m : ℕ) : ℝ) := by linarith
    rw [le_div_iff₀ h2pos] at hSep
    have hNatR : ((2 ^ m : ℕ) : ℝ) ≤ ((81 * Q ^ 2 : ℕ) : ℝ) := by
      push_cast at hSep ⊢; linarith
    exact_mod_cast hNatR
  · -- `4 ^ m < 3 * Q`, so `Q ≥ 1` and `2 ^ m ≤ 4 ^ m < 3 * Q ≤ 81 * Q ^ 2`.
    have h4ge : 4 ≤ 4 ^ m := by
      calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hQ1 : 1 ≤ Q := by omega
    have h2le4 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
    have hQle : Q ≤ Q ^ 2 := by nlinarith
    omega

/-- `ℤ_4^{m-1} × ℤ_2^2` is `1 / 4`-far from `isoZ4PowClass` for every `m ≥ 1` and every
labeling `e : Z4Z2 m ≃ Fin (4 ^ m)`. -/
theorem z4Z2_quarter_far_from_isoZ4PowClass {m : ℕ} (hm : 1 ≤ m)
    (e : Z4Z2 m ≃ Fin (4 ^ m)) :
    IsFarFromClass isoZ4PowClass (transportOp (fun x y : Z4Z2 m => x * y) e) (1 / 4 : ℝ) := by
  rw [isFarFromClass_iff]
  intro op' hop'
  obtain ⟨G', hG'mul, hG'C⟩ := inClass_iff.mp hop'
  have hInG : InClassGroup isoZ4PowClass (OnGroup G') := by
    let eF := Fintype.equivFin (OnGroup G')
    exact inClassGroup_iff.mpr
      ⟨transportCommGroup eF, ⟨transportCommMulEquiv eF⟩,
        isIsoClosed_isoZ4PowClass.of_mulEquiv G' (transportCommGroup eF)
          (transportCommMulEquiv eF) hG'C⟩
  obtain ⟨k, ⟨eK⟩⟩ := inClassGroup_isoZ4PowClass_iff.mp hInG
  have hcardK : 4 ^ m = 4 ^ k := by
    have h1 := Fintype.card_congr eK.toEquiv
    rw [Fintype.card_congr (onGroupEquiv G'), Fintype.card_fin, card_z4Pow k] at h1
    exact h1
  have hkm : k = m := (Nat.pow_right_injective (by decide : 2 ≤ 4) hcardK).symm
  subst k
  let eAdd1 : (Fin m → ZMod 4) ≃ Z4Pow m :=
    Equiv.piCongrRight fun _ => Multiplicative.ofAdd
  let eAdd2 : Z4Z2 m ≃ (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2) :=
    Equiv.prodCongr (Equiv.piCongrRight fun _ => Multiplicative.toAdd)
      (Equiv.piCongrRight fun _ => Multiplicative.toAdd)
  let f : (Fin m → ZMod 4) ≃ (Fin (m - 1) → ZMod 4) × (Fin 2 → ZMod 2) :=
    eAdd1.trans (eK.symm.toEquiv.trans ((onGroupEquiv G').trans (e.symm.trans eAdd2)))
  have hQF := z4Pow_vs_z4Pow_mul_z2Sq_quarter_far hm f
  rw [isFarFromOp_iff, Fintype.card_fin]
  have hCardEq :
      (Finset.univ.filter fun p : (Fin m → ZMod 4) × (Fin m → ZMod 4) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2).card =
      hammingDist (transportOp (fun x y : Z4Z2 m => x * y) e) op' := by
    rw [hammingDist_eq_card_filter]
    let gEq : (Fin m → ZMod 4) ≃ Fin (4 ^ m) :=
      eAdd1.trans (eK.symm.toEquiv.trans (onGroupEquiv G'))
    refine Finset.card_bij (fun p _ => (gEq p.1, gEq p.2)) (fun p hp => ?_) ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro hEq; apply hp
      have hG'eq : G'.mul (gEq p.1) (gEq p.2) = gEq (p.1 + p.2) := by
        have hm' := eK.symm.map_mul (eAdd1 p.1) (eAdd1 p.2)
        have hadd1 : eAdd1 (p.1 + p.2) = eAdd1 p.1 * eAdd1 p.2 := by
          ext j; simp [eAdd1, ofAdd_add]
        rw [← hadd1] at hm'
        have hval := congrArg OnGroup.val hm'
        rw [onGroup_mul_val] at hval
        simpa [gEq, onGroupEquiv_apply] using hval.symm
      have hopEq : op' (gEq p.1) (gEq p.2) = gEq (p.1 + p.2) := by rw [← hG'mul, hG'eq]
      have htr : e (e.symm (gEq p.1) * e.symm (gEq p.2)) = gEq (p.1 + p.2) := by
        simpa [transportOp_apply, hopEq] using hEq
      have heS : e.symm (gEq (p.1 + p.2)) = e.symm (gEq p.1) * e.symm (gEq p.2) := by
        rw [← htr, Equiv.symm_apply_apply]
      have hfEq : ∀ x, f x = eAdd2 (e.symm (gEq x)) := fun _ => rfl
      rw [hfEq, hfEq, hfEq, heS]
      apply Prod.ext <;> ext j <;> simp [eAdd2, toAdd_mul]
    · intro p₁ _ p₂ _ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext (gEq.injective h1) (gEq.injective h2)
    · intro q hq
      refine ⟨(gEq.symm q.1, gEq.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      intro hEq; apply hq
      have hG'eq : G'.mul q.1 q.2 = gEq (gEq.symm q.1 + gEq.symm q.2) := by
        have hm' := eK.symm.map_mul (eAdd1 (gEq.symm q.1)) (eAdd1 (gEq.symm q.2))
        have hadd1 : eAdd1 (gEq.symm q.1 + gEq.symm q.2) =
            eAdd1 (gEq.symm q.1) * eAdd1 (gEq.symm q.2) := by
          ext j; simp [eAdd1, ofAdd_add]
        rw [← hadd1] at hm'
        have hval := congrArg OnGroup.val hm'
        rw [onGroup_mul_val] at hval
        simpa [gEq, onGroupEquiv_apply, onGroupEquiv_symm_apply] using hval.symm
      have hfAdd : ∀ a b : Z4Z2 m, eAdd2 (a * b) = eAdd2 a + eAdd2 b := fun a b => by
        apply Prod.ext <;> ext j <;> simp [eAdd2, toAdd_mul]
      have hfEq : ∀ x, f x = eAdd2 (e.symm (gEq x)) := fun _ => rfl
      rw [hfEq, hfEq, hfEq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hfAdd] at hEq
      have hInv := eAdd2.injective hEq
      have hOp : e (e.symm q.1 * e.symm q.2) = gEq (gEq.symm q.1 + gEq.symm q.2) := by
        rw [← hInv, Equiv.apply_symm_apply]
      rw [transportOp_apply, ← hG'mul, hG'eq, hOp]
  rw [← hCardEq]; exact hQF

/-- **`Theorem \ref{lb03}` (`main.tex:562-570`) — FS-Model `Ω(|G|^{1/4})` Lower Bound for
`isoZ4PowClass` (for all `0 < ε ≤ 1 / 4`, covering `ε < 1 / 4` and `ε < 1 / 23`)**: Every
`Q`-query FS-model tester for `isoZ4PowClass` on size `4 ^ m` (`m ≥ 1`) satisfies
`2 ^ m ≤ 81 * Q ^ 2` and `4 ^ m ≤ 6561 * Q ^ 4` (`Q = Ω(|G|^{1/4})`). -/
theorem theorem_lb03_fs {ε : ℝ} (_hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m)
    (T : FSTester (4 ^ m)) (Q : ℕ) (hT : IsFSTester T isoZ4PowClass ε Q) :
    2 ^ m ≤ 81 * Q ^ 2 ∧ 4 ^ m ≤ 6561 * Q ^ 4 := by
  have hH1 : ∀ e : Z4Pow m ≃ Fin (4 ^ m),
      2 / 3 ≤ fsAcceptProb T (transportOp (fun x y => x * y) e) := fun e => by
    apply hT.accept
    have hInG : InClassGroup isoZ4PowClass (Z4Pow m) :=
      inClassGroup_isoZ4PowClass_iff.mpr ⟨m, ⟨MulEquiv.refl _⟩⟩
    exact inClass_transportOp isIsoClosed_isoZ4PowClass hInG e
  have hH2 : ∀ e : Z4Z2 m ≃ Fin (4 ^ m),
      fsAcceptProb T (transportOp (fun x y => x * y) e) ≤ 1 / 3 := fun e => by
    apply hT.reject
    have h14 := z4Z2_quarter_far_from_isoZ4PowClass hm e
    rw [isFarFromClass_iff] at h14 ⊢
    intro op' hop'
    have h := isFarFromOp_iff.mp (h14 op' hop')
    rw [isFarFromOp_iff]
    have hsq : (0 : ℝ) ≤ (Fintype.card (Fin (4 ^ m)) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have h2m := lemma_isoKnown_fs hm T hT.queryBounded hH1 hH2
  refine ⟨h2m, ?_⟩
  have h4eq : 4 ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4eq]
  calc (2 ^ m) ^ 2 ≤ (81 * Q ^ 2) ^ 2 := Nat.pow_le_pow_left h2m 2
    _ = 6561 * Q ^ 4 := by ring

/-- **Introduction Theorem 1.3 (`main.tex:92-94`)**: There exists an isomorphism-closed subclass
`𝒞` of finite abelian groups (`isoZ4PowClass`) such that every FS-model tester for `𝒞` with
`0 < ε < 1 / 4` makes at least `Ω(|G|^{1/4})` queries on infinitely many sizes (`|G| = 4^m`). -/
theorem intro_thm_1_3 :
    ∃ 𝒞 : AbelianClass, IsIsoClosed 𝒞 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
        ∀ m ≥ 1, ∀ (T : FSTester (4 ^ m)) (Q : ℕ), IsFSTester T 𝒞 ε Q →
          4 ^ m ≤ 6561 * Q ^ 4 :=
  ⟨isoZ4PowClass, isIsoClosed_isoZ4PowClass, fun hε hε4 _ hm T Q hT =>
    (theorem_lb03_fs hε (le_of_lt hε4) hm T Q hT).2⟩


end Papers.arxiv_2606_23162
