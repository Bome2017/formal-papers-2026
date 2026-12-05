module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
public import Papers.arxiv_2605_12040.AugmGreedy
import Papers.arxiv_2605_12040.Approximation
import Papers.arxiv_2605_12040.PositionAuctions
import Mathlib.Tactic.Linarith

/-!
# Lemma 4 (`lem:not-unassigned`) for Mechanism 3 on Position Auctions

Formalizes **Lemma 4 (`lem:not-unassigned`, `main.tex:525-529`)** from *Position Auctions with a
Capacity Constraint* (`arXiv:2605.12040`): if agent `i*` is assigned to position `j*` under a
strictly positive bid profile `b`, then under an increased bid `v' > b i*`, agent `i*` cannot be
displaced from an earlier position `j' < j*` and remain permanently unassigned.

## Main results

* `lemma_not_unassigned`: **Lemma 4 (`lem:not-unassigned`, `main.tex:525-529`)**.
-/

public section

namespace Papers.arxiv_2605_12040

/-! ### Lemma 4 (`lem:not-unassigned`): No Permanent Unassignment After Displacement -/

/-- Single non-quiescent cascade chain helper: if `t_a` is quiescent with `minPair = (x, y)` and
every intermediate step `t ∈ (t_a, t_a + m]` (`m ≥ 1`) is non-quiescent, then at `t_a + m` the
displaced agent `d` from `j_d ≥ y` satisfies the cascade properties, occupied `j_d` at `t_a`, and
every position `r > j_d` is untouched since `t_a`. -/
private theorem mech3Fix_single_cascade {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {t_a : ℕ} (hq_a : IsQuiescent (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a))
    (hne_a : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a).active.Nonempty)
    {x : Fin n} {y : Fin k}
    (hmin_a : minPair (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a).active hne_a = (x, y))
    (m : ℕ) (hm1 : 1 ≤ m)
    (hnonq : ∀ s, 1 ≤ s → s ≤ m →
      ¬ IsQuiescent (P.toMatchingInstance b)
          (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) (t_a + s))) :
    let inst := P.toMatchingInstance b
    let st_a := augmGreedyTrace .mech3Fix inst t_a
    let st := augmGreedyTrace .mech3Fix inst (t_a + m)
    ∃ (d : Fin n) (j_d : Fin k),
      (d, j_d) ∈ st.examined ∧
      (∀ j', st.occ j' ≠ some d) ∧
      (∀ r ∈ st.examined, ∀ q ∈ st.active, q.1 ≠ d → pairLt inst r q) ∧
      P.size d ≤ st.remCap ∧
      (∀ j' : Fin k, j_d < j' → ∀ ip, st.occ j' = some ip → agentBetter P b d ip) ∧
      (x, y) ∈ st.examined ∧
      (∀ r ∈ st.examined, r = (x, y) ∨ pairLt inst r (x, y)) ∧
      y ≤ j_d ∧
      st_a.occ j_d = some d ∧
      (∀ r : Fin k, j_d < r → st.occ r = st_a.occ r) := by
  set inst := P.toMatchingInstance b
  set st_a := augmGreedyTrace .mech3Fix inst t_a
  induction m with
  | zero => omega
  | succ m ih =>
    have hnonq_m : ¬ IsQuiescent inst (augmGreedyTrace .mech3Fix inst (t_a + (m + 1))) :=
      hnonq (m + 1) (Nat.succ_pos m) le_rfl
    cases m with
    | zero =>
      have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst t_a).2.1
      have hm := (augmGreedyTrace_active_and_matching .mech3Fix inst t_a).1
      have hocc_ex := (augmGreedyTrace_active_and_matching .mech3Fix inst t_a).2.2
      have hp_mem : (x, y) ∈ st_a.active := hmin_a ▸ minPair_mem inst st_a.active hne_a
      have hp_unass : ∀ j', st_a.occ j' ≠ some x := (hact (x, y)).1 hp_mem |>.2
      have hall_lt : ∀ r ∈ insert (x, y) st_a.examined, ∀ q ∈ st_a.active.erase (x, y),
          pairLt inst r q := by
        intro r hr q hq'
        have hq_mem : q ∈ st_a.active := Finset.mem_of_mem_erase hq'
        have hq_ne : q ≠ (x, y) := Finset.ne_of_mem_erase hq'
        rcases Finset.mem_insert.1 hr with rfl | hr'
        · rcases minPair_le inst st_a.active hne_a hq_mem with heq | hlt
          · exact absurd (heq.trans hmin_a) hq_ne
          · rw [hmin_a] at hlt; exact hlt
        · exact hq_a r hr' q hq_mem
      have hstep : augmGreedyTrace .mech3Fix inst (t_a + 1) = augmGreedyStep .mech3Fix inst st_a :=
        rfl
      dsimp only at hnonq_m ⊢
      rw [hstep] at hnonq_m ⊢
      classical
      cases hhalt : st_a.halted with
      | true =>
        rw [augmGreedyStep_of_halted .mech3Fix inst hhalt] at hnonq_m
        exact absurd hq_a hnonq_m
      | false =>
        cases hj : st_a.occ y with
        | none =>
          by_cases hfit : inst.size x ≤ st_a.remCap
          · rw [augmGreedyStep_none_fit .mech3Fix inst hhalt hne_a hmin_a hj hfit] at hnonq_m
            exact absurd (fun r hr q hq' ↦ hall_lt r hr q (Finset.mem_filter.1 hq').1) hnonq_m
          · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhalt hne_a hmin_a hj hfit rfl]
              at hnonq_m
            exact absurd hq_a hnonq_m
        | some ip =>
          by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st_a.remCap (inst.size x)
              (inst.size ip)
          · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst x ip y
            · rw [augmGreedyStep_some_replace .mech3Fix inst hhalt hne_a hmin_a hj hfit hrep]
              dsimp only
              have hfit' : P.size x ≤ st_a.remCap := hfit
              have hip_ne : ip ≠ x := fun h ↦ hp_unass y (hj.trans (congrArg some h))
              refine ⟨ip, y, Finset.mem_insert_of_mem (hocc_ex y ip hj), ?_, ?_, ?_, ?_,
                Finset.mem_insert_self _ _, ?_, le_rfl, hj, ?_⟩
              · intro j' h'
                by_cases hj' : j' = y
                · subst hj'; rw [Function.update_self] at h'
                  exact hip_ne (Option.some.inj h').symm
                · rw [Function.update_of_ne hj'] at h'
                  exact hj' (hm j' y ip h' hj)
              · intro r hr q hq' hqne
                rcases Finset.mem_union.1 hq' with h1 | h2
                · exact hall_lt r hr q (Finset.mem_filter.1 h1).1
                · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
              · change P.size ip ≤ st_a.remCap + P.size ip - P.size x; linarith
              · intro j' hlt u hu
                rw [Function.update_of_ne (ne_of_gt hlt)] at hu
                obtain ⟨i₁, hi₁, hbi⟩ := mech3Fix_occ_prefix_and_better hP hb t_a hlt hu
                have : i₁ = ip := Option.some.inj (hi₁.symm.trans hj)
                exact this ▸ hbi
              · intro r hr
                rcases Finset.mem_insert.1 hr with rfl | hr'
                · exact Or.inl rfl
                · exact Or.inr (hq_a r hr' (x, y) hp_mem)
              · intro r hr; exact Function.update_of_ne (ne_of_gt hr) (some x) st_a.occ
            · rw [augmGreedyStep_some_reject .mech3Fix inst hhalt hne_a hmin_a hj hfit hrep]
                at hnonq_m
              exact absurd hall_lt hnonq_m
          · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhalt hne_a hmin_a hj hfit rfl]
              at hnonq_m
            exact absurd hq_a hnonq_m
    | succ m' =>
      obtain ⟨d, j_d, hd_ex, hd_un, hother, hdfit, hbetter, hxy_ex, hmax, hy_le, hocc_a_d,
          huntouch⟩ :=
        ih (Nat.succ_pos m') (fun s hs1 hsm ↦ hnonq s hs1 (Nat.le_succ_of_le hsm))
      set st := augmGreedyTrace .mech3Fix inst (t_a + (m' + 1))
      have hnonq_prev : ¬ IsQuiescent inst st :=
        hnonq (m' + 1) (Nat.succ_pos m') (Nat.le_succ _)
      have hact := (augmGreedyTrace_active_and_matching .mech3Fix inst (t_a + (m' + 1))).2.1
      have hm := (augmGreedyTrace_active_and_matching .mech3Fix inst (t_a + (m' + 1))).1
      have hocc_ex := (augmGreedyTrace_active_and_matching .mech3Fix inst (t_a + (m' + 1))).2.2
      have hhh : st.halted = false := by
        cases h : st.halted with
        | false => rfl
        | true => exact absurd (mech3Fix_quiescent_of_halted hP hb h) hnonq_prev
      have hne : st.active.Nonempty := by
        by_contra hemp
        exact hnonq_prev fun _ _ q hq ↦ absurd ⟨q, hq⟩ hemp
      set p := minPair inst st.active hne
      have hp_mem : p ∈ st.active := minPair_mem inst st.active hne
      have hp_not_ex : p ∉ st.examined := (hact p).1 hp_mem |>.1
      have hp1_eq : p.1 = d := by
        by_contra hpne
        apply hnonq_prev
        intro r hr q hq'
        have hrp : pairLt inst r p := hother r hr p hp_mem hpne
        rcases minPair_le inst st.active hne hq' with rfl | hlt
        · exact hrp
        · exact pairLt_trans inst hrp hlt
      have hp_lt_xy : pairLt inst p (x, y) := by
        rcases pairLt_trichotomy inst p (x, y) with hlt | heq | hgt
        · exact hlt
        · exact absurd (heq ▸ hxy_ex) hp_not_ex
        · exfalso
          apply hnonq_prev
          intro r hr q hq'
          have hrp : pairLt inst r p := by
            rcases hmax r hr with rfl | hlt
            · exact hgt
            · exact pairLt_trans inst hlt hgt
          rcases minPair_le inst st.active hne hq' with rfl | hlt
          · exact hrp
          · exact pairLt_trans inst hrp hlt
      have hjd_lt : j_d < p.2 := by
        rcases lt_trichotomy j_d p.2 with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hp_eq : p = (d, j_d) := Prod.ext hp1_eq heq.symm
          exact hp_not_ex (hp_eq ▸ hd_ex)
        · exact absurd ((mech3Fix_examined_pos_prefix hP hb (t_a + (m' + 1))).1 d p.2 j_d hgt
            hd_ex) (hp1_eq ▸ hp_not_ex)
      have hp_fit : inst.size p.1 ≤ st.remCap := by
        change P.size p.1 ≤ st.remCap; rw [hp1_eq]; exact hdfit
      have hstep : augmGreedyTrace .mech3Fix inst (t_a + (m' + 1 + 1)) =
          augmGreedyStep .mech3Fix inst st := rfl
      dsimp only at hnonq_m ⊢
      rw [hstep] at hnonq_m ⊢
      classical
      have hp_def : minPair inst st.active hne = p := rfl
      cases hj : st.occ p.2 with
      | none =>
        rw [augmGreedyStep_none_fit .mech3Fix inst hhh hne hp_def hj hp_fit] at hnonq_m
        exfalso
        apply hnonq_m
        intro r hr q hq'
        have hq_er : q ∈ st.active.erase p := (Finset.mem_filter.1 hq').1
        have hq_ne_d : q.1 ≠ d := hp1_eq ▸ (Finset.mem_filter.1 hq').2
        have hq_act : q ∈ st.active := Finset.mem_of_mem_erase hq_er
        rcases Finset.mem_insert.1 hr with rfl | hr'
        · rcases minPair_le inst st.active hne hq_act with heq | hlt
          · exact absurd heq (Finset.ne_of_mem_erase hq_er)
          · exact hlt
        · exact hother r hr' q hq_act hq_ne_d
      | some ip =>
        have hfit_occ : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p.1)
            (inst.size ip) := hp_fit
        have hbet_dip : agentBetter P b d ip := hbetter p.2 hjd_lt ip hj
        have hrep : AugmGreedyMode.mech3Fix.replaces inst p.1 ip p.2 :=
          (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p.2)).2 (hp1_eq ▸ hbet_dip)
        rw [augmGreedyStep_some_replace .mech3Fix inst hhh hne hp_def hj hfit_occ hrep]
        dsimp only
        have hip_ne : ip ≠ p.1 := fun h ↦ hd_un p.2 (hj.trans (congrArg some (h.trans hp1_eq)))
        refine ⟨ip, p.2, Finset.mem_insert_of_mem (hocc_ex p.2 ip hj), ?_, ?_, ?_, ?_,
          Finset.mem_insert_of_mem hxy_ex, ?_, le_trans hy_le hjd_lt.le,
          (huntouch p.2 hjd_lt).symm.trans hj, ?_⟩
        · intro j' h'
          by_cases hj' : j' = p.2
          · subst hj'; rw [Function.update_self] at h'
            exact hip_ne (Option.some.inj h').symm
          · rw [Function.update_of_ne hj'] at h'
            exact hj' (hm j' p.2 ip h' hj)
        · intro r hr q hq' hqne
          rcases Finset.mem_union.1 hq' with h1 | h2
          · have hq_er : q ∈ st.active.erase p := (Finset.mem_filter.1 h1).1
            have hq_ne_d : q.1 ≠ d := hp1_eq ▸ (Finset.mem_filter.1 h1).2
            have hq_act : q ∈ st.active := Finset.mem_of_mem_erase hq_er
            rcases Finset.mem_insert.1 hr with rfl | hr'
            · rcases minPair_le inst st.active hne hq_act with heq | hlt
              · exact absurd heq (Finset.ne_of_mem_erase hq_er)
              · exact hlt
            · exact hother r hr' q hq_act hq_ne_d
          · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
        · change P.size ip ≤ st.remCap + P.size ip - P.size p.1
          rw [hp1_eq]; linarith
        · intro j' hlt u hu
          rw [Function.update_of_ne (ne_of_gt hlt)] at hu
          obtain ⟨i₁, hi₁, hbi⟩ := mech3Fix_occ_prefix_and_better hP hb (t_a + (m' + 1)) hlt hu
          have : i₁ = ip := Option.some.inj (hi₁.symm.trans hj)
          exact this ▸ hbi
        · intro r hr
          rcases Finset.mem_insert.1 hr with rfl | hr'
          · exact Or.inr hp_lt_xy
          · exact hmax r hr'
        · intro r hr
          rw [Function.update_of_ne (ne_of_gt hr)]
          exact huntouch r (lt_trans hjd_lt hr)

private theorem mech3Fix_step_examined_subset {n k : ℕ} (inst : MatchingInstance n k)
    {st : AugmGreedyState n k} (hh : st.halted = false) (hne : st.active.Nonempty) :
    (augmGreedyStep .mech3Fix inst st).examined ⊆
      insert (minPair inst st.active hne) st.examined := by
  classical
  refine augmGreedyStep_cases .mech3Fix inst st
    (fun s ↦ s.examined ⊆ insert (minPair inst st.active hne) st.examined)
    (fun h ↦ by rw [hh] at h; cases h)
    (fun _ hemp ↦ absurd hne hemp)
    (fun _ _ _ hp _ _ ↦ hp ▸ Finset.Subset.refl _)
    (fun _ _ _ _ _ ↦ Finset.subset_insert _ _)
    (fun _ _ _ hp ↦ hp ▸ Finset.Subset.refl _)
    (fun _ _ _ hp _ _ _ _ ↦ hp ▸ Finset.Subset.refl _)

/-- After a quiescent step `t_a` pops `(x, y)` without halting, there is a later quiescent step
`t_q > t_a` whose examined set contains `(x, y)` and is bounded above by `(x, y)` in `pairLt`. -/
private theorem mech3Fix_first_quiescent_after {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    {t_a : ℕ} (hq_a : IsQuiescent (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a))
    (hh_a : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a).halted = false)
    (hne_a : (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a).active.Nonempty)
    {x : Fin n} {y : Fin k}
    (hmin_a : minPair (P.toMatchingInstance b)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t_a).active hne_a = (x, y))
    (hxy_ex1 : (x, y) ∈ (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) (t_a + 1)).examined) :
    let inst := P.toMatchingInstance b
    ∃ t_q > t_a,
      IsQuiescent inst (augmGreedyTrace .mech3Fix inst t_q) ∧
      (x, y) ∈ (augmGreedyTrace .mech3Fix inst t_q).examined ∧
      ∀ r ∈ (augmGreedyTrace .mech3Fix inst t_q).examined, r = (x, y) ∨ pairLt inst r (x, y) := by
  classical
  set inst := P.toMatchingInstance b
  have hex_q : ∃ m : ℕ, 1 ≤ m ∧ IsQuiescent inst (augmGreedyTrace .mech3Fix inst (t_a + m)) := by
    refine ⟨n * k + 1, Nat.succ_pos _, mech3Fix_quiescent_of_halted hP hb ?_⟩
    rw [augmGreedyTrace_eq_of_halted .mech3Fix inst (augmGreedyFinal_halted .mech3Fix inst)
      (Nat.le_add_left _ _)]
    exact augmGreedyFinal_halted .mech3Fix inst
  set m := Nat.find hex_q
  have hm_spec : 1 ≤ m ∧ IsQuiescent inst (augmGreedyTrace .mech3Fix inst (t_a + m)) :=
    Nat.find_spec hex_q
  refine ⟨t_a + m, by omega, hm_spec.2,
    augmGreedyTrace_examined_mono .mech3Fix inst (by omega : t_a + 1 ≤ t_a + m) hxy_ex1, ?_⟩
  cases hm_eq : m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero =>
      -- `m = 1`: examined set at `t_a + 1` is `insert (x, y) (st t_a).examined`!
      set st_a := augmGreedyTrace .mech3Fix inst t_a
      have hex1_sub : (augmGreedyTrace .mech3Fix inst (t_a + 1)).examined ⊆
          insert (x, y) st_a.examined :=
        hmin_a ▸ mech3Fix_step_examined_subset inst hh_a hne_a
      intro r hr
      rcases Finset.mem_insert.1 (hex1_sub hr) with rfl | hr'
      · exact Or.inl rfl
      · exact Or.inr (hq_a r hr' (x, y) (hmin_a ▸ minPair_mem inst st_a.active hne_a))
    | succ m'' =>
      have hnonq : ∀ s, 1 ≤ s → s ≤ m'' + 1 →
          ¬ IsQuiescent inst (augmGreedyTrace .mech3Fix inst (t_a + s)) := by
        intro s hs1 hsm hqs
        have hlt : s < m := by omega
        exact Nat.find_min hex_q hlt ⟨hs1, hqs⟩
      obtain ⟨d, _, _, _, hother, _, _, hxy_ex, hmax, _, _, _⟩ :=
        mech3Fix_single_cascade hP hb hq_a hne_a hmin_a (m'' + 1) (Nat.succ_pos _) hnonq
      set st := augmGreedyTrace .mech3Fix inst (t_a + (m'' + 1))
      have hnonq_prev : ¬ IsQuiescent inst st := hnonq (m'' + 1) (Nat.succ_pos _) le_rfl
      have hhh : st.halted = false := by
        cases h : st.halted with
        | false => rfl
        | true => exact absurd (mech3Fix_quiescent_of_halted hP hb h) hnonq_prev
      have hne : st.active.Nonempty := by
        by_contra hemp
        exact hnonq_prev fun _ _ q hq ↦ absurd ⟨q, hq⟩ hemp
      set p := minPair inst st.active hne
      have hp_not_ex : p ∉ st.examined :=
        ((augmGreedyTrace_active_and_matching .mech3Fix inst (t_a + (m'' + 1))).2.1 p).1
          (minPair_mem inst st.active hne) |>.1
      have hp_lt_xy : pairLt inst p (x, y) := by
        rcases pairLt_trichotomy inst p (x, y) with hlt | heq | hgt
        · exact hlt
        · exact absurd (heq ▸ hxy_ex) hp_not_ex
        · exfalso
          apply hnonq_prev
          intro r hr q hq'
          have hrp : pairLt inst r p := by
            rcases hmax r hr with rfl | hlt
            · exact hgt
            · exact pairLt_trans inst hlt hgt
          rcases minPair_le inst st.active hne hq' with rfl | hlt
          · exact hrp
          · exact pairLt_trans inst hrp hlt
      have hex_sub : (augmGreedyTrace .mech3Fix inst (t_a + (m'' + 1 + 1))).examined ⊆
          insert p st.examined :=
        mech3Fix_step_examined_subset inst hhh hne
      intro r hr
      rcases Finset.mem_insert.1 (hex_sub hr) with rfl | hr'
      · exact Or.inr hp_lt_xy
      · exact hmax r hr'

/-- If `iStar` is unassigned in `canonMatch P (Function.update b iStar v') S'` (`b iStar < v'`),
`S` and `S'` agree on all agents `u ≠ iStar`, and `(iStar, r) ∈ S → (iStar, r) ∈ S'`, then
`canonMatch P b S = canonMatch P (Function.update b iStar v') S'`. -/
private theorem canonMatch_eq_of_unassigned_iStar {n k : ℕ} (P : PositionAuction n k)
    (b : Fin n → ℝ) (iStar : Fin n) (v' : ℝ) (hinc : b iStar < v')
    (S S' : Finset (Fin n × Fin k))
    (hagree : ∀ u : Fin n, u ≠ iStar → ∀ r : Fin k, (u, r) ∈ S ↔ (u, r) ∈ S')
    (hi_sub : ∀ r : Fin k, (iStar, r) ∈ S → (iStar, r) ∈ S')
    (hi_unass : ∀ r : Fin k, canonMatch P (Function.update b iStar v') S' r ≠ some iStar) :
    canonMatch P b S = canonMatch P (Function.update b iStar v') S' := by
  set b' := Function.update b iStar v'
  refine (eq_canonMatch_of_spec P b S (canonMatch P b' S') fun j ↦ ⟨?_, ?_⟩).symm
  · intro i hi
    have hi_ne : i ≠ iStar := fun h ↦ hi_unass j (h ▸ hi)
    obtain ⟨hiS', hi_un, hi_max⟩ := (canonMatch_spec P b' S' j).1 i hi
    refine ⟨(hagree i hi_ne j).2 hiS', hi_un, fun u huS hun ↦ ?_⟩
    by_cases hu : u = iStar
    · subst hu
      rcases hi_max u (hi_sub j huS) hun with heq | hbet'
      · exact absurd heq.symm hi_ne
      · exact Or.inr (agentBetter_of_update_right P b hinc hi_ne hbet')
    · rcases hi_max u ((hagree u hu j).1 huS) hun with rfl | hbet'
      · exact Or.inl rfl
      · exact Or.inr ((agentBetter_update_ne P b iStar v' hi_ne hu).1 hbet')
  · intro hnone u huS
    have huS' : (u, j) ∈ S' := by
      by_cases hu : u = iStar
      · subst hu; exact hi_sub j huS
      · exact (hagree u hu j).1 huS
    exact (canonMatch_spec P b' S' j).2 hnone u huS'

/-- Existence of largest quiescent step `t_q ≤ t_end` in any trace of Mechanism 3. -/
private theorem exists_last_quiescent {n k : ℕ} (inst : MatchingInstance n k) (t_end : ℕ) :
    ∃ t_q ≤ t_end,
      IsQuiescent inst (augmGreedyTrace .mech3Fix inst t_q) ∧
      ∀ s, t_q < s → s ≤ t_end → ¬ IsQuiescent inst (augmGreedyTrace .mech3Fix inst s) := by
  classical
  let Q := (Finset.range (t_end + 1)).filter fun s ↦
    IsQuiescent inst (augmGreedyTrace .mech3Fix inst s)
  have hQne : Q.Nonempty := by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), ?_⟩⟩
    intro p hp; simp at hp
  set t_q := Q.max' hQne
  have htq_mem := Q.max'_mem hQne
  have htq_le : t_q ≤ t_end :=
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 htq_mem).1)
  have htq_q : IsQuiescent inst (augmGreedyTrace .mech3Fix inst t_q) :=
    (Finset.mem_filter.1 htq_mem).2
  refine ⟨t_q, htq_le, htq_q, fun s hgt hle hqs ↦ ?_⟩
  have hs_mem : s ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle), hqs⟩
  exact absurd (Q.le_max' s hs_mem) (not_le_of_gt hgt)

/-- If the trace has not halted by step `t₂`, it was not halted at any earlier step `t₁ ≤ t₂`. -/
private theorem not_halted_of_le {n k : ℕ} (inst : MatchingInstance n k) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hh₂ : (augmGreedyTrace .mech3Fix inst t₂).halted = false) :
    (augmGreedyTrace .mech3Fix inst t₁).halted = false := by
  cases h : (augmGreedyTrace .mech3Fix inst t₁).halted with
  | false => rfl
  | true =>
    rw [augmGreedyTrace_eq_of_halted .mech3Fix inst h hle, h] at hh₂; cases hh₂

/-- If `t₁ < t₂` and the trace has not halted by `t₂`, then `active` at `t₁` is nonempty. -/
private theorem active_nonempty_of_lt_not_halted {n k : ℕ} (inst : MatchingInstance n k)
    {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (hh₂ : (augmGreedyTrace .mech3Fix inst t₂).halted = false) :
    (augmGreedyTrace .mech3Fix inst t₁).active.Nonempty := by
  have hh₁ := not_halted_of_le inst hlt.le hh₂
  by_contra hemp
  have hh_next : (augmGreedyTrace .mech3Fix inst (t₁ + 1)).halted = true := by
    rw [augmGreedyTrace_succ, augmGreedyStep_of_empty .mech3Fix inst hh₁ hemp]
  rw [augmGreedyTrace_eq_of_halted .mech3Fix inst hh_next (Nat.succ_le_of_lt hlt), hh_next] at hh₂
  cases hh₂

/-- State synchronization relation on non-`iStar` agents used in the lockstep proof of Lemma 4. -/
private def SyncStates {n k : ℕ} (iStar : Fin n) (st st' : AugmGreedyState n k) : Prop :=
  st.occ = st'.occ ∧
  st.remCap = st'.remCap ∧
  (∀ j, st.occ j ≠ some iStar) ∧
  (∀ u : Fin n, u ≠ iStar → ∀ r : Fin k, (u, r) ∈ st.examined ↔ (u, r) ∈ st'.examined)

private theorem syncStates_active_iff {n k : ℕ} {P : PositionAuction n k}
    {b : Fin n → ℝ} {iStar : Fin n} {v' : ℝ} {t t' : ℕ}
    (hsync : SyncStates iStar
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t)
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v')) t'))
    {u : Fin n} (hu : u ≠ iStar) (r : Fin k) :
    (u, r) ∈ (augmGreedyTrace .mech3Fix (P.toMatchingInstance b) t).active ↔
      (u, r) ∈ (augmGreedyTrace .mech3Fix
        (P.toMatchingInstance (Function.update b iStar v')) t').active := by
  have h1 := (augmGreedyTrace_active_and_matching .mech3Fix (P.toMatchingInstance b) t).2.1 (u, r)
  have h2 := (augmGreedyTrace_active_and_matching .mech3Fix
    (P.toMatchingInstance (Function.update b iStar v')) t').2.1 (u, r)
  rw [h1, h2, hsync.1, hsync.2.2.2 u hu r]

/-- **Lemma 4 (`lem:not-unassigned`, `main.tex:525-529`)**: suppose under a strictly positive bid
profile `b` agent `iStar` is assigned to position `jStar` by Mechanism 3. Under an increased bid
`v' > b iStar` (`b' = Function.update b iStar v'`), if `iStar` occupies an earlier position
`j' < jStar` at step `t_disp` and is displaced at step `t_disp + 1`, then `iStar` must be
re-assigned to some position at a later step `t₃ > t_disp`. -/
theorem lemma_not_unassigned {n k : ℕ} {P : PositionAuction n k}
    (hP : StrictPositionAuction P) {b : Fin n → ℝ} (hbpos : ∀ i, 0 < b i)
    {iStar : Fin n} {v' : ℝ} (hinc : b iStar < v')
    {jStar j' : Fin k} (hjlt : j' < jStar)
    (hocc_b : augmGreedyFix (P.toMatchingInstance b) jStar = some iStar)
    (t_disp : ℕ)
    (hocc_disp : (augmGreedyTrace .mech3Fix
      (P.toMatchingInstance (Function.update b iStar v')) t_disp).occ j' = some iStar)
    (hdisp_next : ∀ r : Fin k, (augmGreedyTrace .mech3Fix
      (P.toMatchingInstance (Function.update b iStar v')) (t_disp + 1)).occ r ≠ some iStar) :
    ∃ t₃ > t_disp, ∃ j₃ : Fin k,
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b iStar v')) t₃).occ j₃ =
        some iStar := by
  classical
  set inst := P.toMatchingInstance b
  set b' := Function.update b iStar v'
  set inst' := P.toMatchingInstance b'
  have hb : ∀ i, 0 ≤ b i := fun i ↦ (hbpos i).le
  have hb'pos : ∀ i, 0 < b' i := fun i ↦ by
    dsimp only [b']
    by_cases hi : i = iStar
    · subst hi; rw [Function.update_self]; linarith [hbpos i]
    · rw [Function.update_of_ne hi]; exact hbpos i
  have hb' : ∀ i, 0 ≤ b' i := fun i ↦ (hb'pos i).le
  -- Suppose for contradiction that `iStar` is NEVER assigned after `t_disp`!
  by_contra hnever
  push Not at hnever
  -- Step 1: Analyze the displacement step `t_disp`!
  set st_d := augmGreedyTrace .mech3Fix inst' t_disp
  set st_d1 := augmGreedyTrace .mech3Fix inst' (t_disp + 1)
  have hhh_d : st_d.halted = false := by
    cases h : st_d.halted with
    | false => rfl
    | true =>
      have heq : st_d1 = st_d := augmGreedyStep_of_halted .mech3Fix inst' h
      exact absurd (heq ▸ hocc_disp) (hdisp_next j')
  have hne_d : st_d.active.Nonempty := by
    by_contra hemp
    have heq : st_d1.occ = st_d.occ := by
      change (augmGreedyStep .mech3Fix inst' st_d).occ = st_d.occ
      rw [augmGreedyStep_of_empty .mech3Fix inst' hhh_d hemp]
    exact absurd (heq ▸ hocc_disp) (hdisp_next j')
  set p_d := minPair inst' st_d.active hne_d
  have hp_d_spec : p_d.2 = j' ∧ P.size p_d.1 ≤ st_d.remCap ∧ agentBetter P b' p_d.1 iStar := by
    have hchange : st_d1.occ j' ≠ some iStar := hdisp_next j'
    change (augmGreedyStep .mech3Fix inst' st_d).occ j' ≠ some iStar at hchange
    have hpd_def : minPair inst' st_d.active hne_d = p_d := rfl
    by_cases hpos : p_d.2 = j'
    · have hocc' : st_d.occ p_d.2 = some iStar := hpos ▸ hocc_disp
      by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st_d.remCap (inst'.size p_d.1)
          (inst'.size iStar)
      · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst' p_d.1 iStar p_d.2
        · exact ⟨hpos, hfit, (mech3Fix_replaces_iff_agentBetter P b' (hP.ctr_pos p_d.2)).1 hrep⟩
        · rw [augmGreedyStep_some_reject .mech3Fix inst' hhh_d hne_d hpd_def hocc' hfit hrep]
            at hchange
          exact absurd hocc_disp hchange
      · rw [augmGreedyStep_some_fail_stop .mech3Fix inst' hhh_d hne_d hpd_def hocc' hfit rfl]
          at hchange
        exact absurd hocc_disp hchange
    · exfalso
      cases hj : st_d.occ p_d.2 with
      | none =>
        by_cases hfit : inst'.size p_d.1 ≤ st_d.remCap
        · rw [augmGreedyStep_none_fit .mech3Fix inst' hhh_d hne_d hpd_def hj hfit] at hchange
          dsimp only at hchange
          rw [Function.update_of_ne (Ne.symm hpos)] at hchange; exact hchange hocc_disp
        · rw [augmGreedyStep_none_fail_stop .mech3Fix inst' hhh_d hne_d hpd_def hj hfit rfl]
            at hchange
          exact hchange hocc_disp
      | some ip =>
        by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st_d.remCap (inst'.size p_d.1)
            (inst'.size ip)
        · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst' p_d.1 ip p_d.2
          · rw [augmGreedyStep_some_replace .mech3Fix inst' hhh_d hne_d hpd_def hj hfit hrep]
              at hchange
            dsimp only at hchange
            rw [Function.update_of_ne (Ne.symm hpos)] at hchange; exact hchange hocc_disp
          · rw [augmGreedyStep_some_reject .mech3Fix inst' hhh_d hne_d hpd_def hj hfit hrep]
              at hchange
            exact hchange hocc_disp
        · rw [augmGreedyStep_some_fail_stop .mech3Fix inst' hhh_d hne_d hpd_def hj hfit rfl]
            at hchange
          exact hchange hocc_disp
  have hst_d1_eq : st_d1.examined = insert p_d st_d.examined ∧
      st_d1.active = ((st_d.active.erase p_d).filter (fun q ↦ q.1 ≠ p_d.1)) ∪
        Finset.univ.filter (fun q : Fin n × Fin k ↦
          q.1 = iStar ∧ q ∉ insert p_d st_d.examined) ∧
      st_d1.halted = false := by
    have hpd_def : minPair inst' st_d.active hne_d = p_d := rfl
    have hocc' : st_d.occ p_d.2 = some iStar := hp_d_spec.1 ▸ hocc_disp
    have hfit' : AugmGreedyMode.mech3Fix.fitsOccupied st_d.remCap (inst'.size p_d.1)
        (inst'.size iStar) := hp_d_spec.2.1
    have hrep' : AugmGreedyMode.mech3Fix.replaces inst' p_d.1 iStar p_d.2 :=
      (mech3Fix_replaces_iff_agentBetter P b' (hP.ctr_pos p_d.2)).2 hp_d_spec.2.2
    have hstep_d : st_d1 = _ :=
      augmGreedyStep_some_replace .mech3Fix inst' hhh_d hne_d hpd_def hocc' hfit' hrep'
    rw [hstep_d]
    exact ⟨rfl, rfl, rfl⟩
  -- Step 2: Find the last quiescent step `t_a ≤ t_disp` starting the cascade!
  obtain ⟨t_a, hta_le, hq_a, hnonq_after⟩ := exists_last_quiescent inst' t_disp
  set st_a := augmGreedyTrace .mech3Fix inst' t_a
  have hhh_a : st_a.halted = false := not_halted_of_le inst' hta_le hhh_d
  have hne_a : st_a.active.Nonempty := by
    rcases eq_or_lt_of_le hta_le with rfl | hlt
    · exact hne_d
    · exact active_nonempty_of_lt_not_halted inst' hlt hhh_d
  set p_a := minPair inst' st_a.active hne_a
  set x := p_a.1
  set y := p_a.2
  have hmin_a : minPair inst' st_a.active hne_a = (x, y) := rfl
  -- Step 3: Show `st_a.occ j' = some iStar`, `y ≤ j'`, `(x, y) ∈ st_d1.examined`,
  -- `∀ r ∈ st_d1.examined, r = (x, y) ∨ pairLt inst' r (x, y)`, and
  -- `∀ r ∈ st_d1.examined, ∀ q ∈ st_d1.active, q.1 ≠ iStar → pairLt inst' r q`!
  have hcascade_d1 :
      st_a.occ j' = some iStar ∧ y ≤ j' ∧ (x, y) ∈ st_d1.examined ∧
      (∀ r ∈ st_d1.examined, r = (x, y) ∨ pairLt inst' r (x, y)) ∧
      (∀ r ∈ st_d1.examined, ∀ q ∈ st_d1.active, q.1 ≠ iStar → pairLt inst' r q) := by
    rcases eq_or_lt_of_le hta_le with rfl | hlt
    · -- `t_a = t_disp`: `p_a = p_d`, `y = j'`!
      have hy_eq : y = j' := hp_d_spec.1
      have hp_mem : p_d ∈ st_d.active := minPair_mem inst' st_d.active hne_d
      have hall_lt : ∀ r ∈ insert p_d st_d.examined, ∀ q ∈ st_d.active.erase p_d,
          pairLt inst' r q := by
        intro r hr q hq'
        have hq_mem : q ∈ st_d.active := Finset.mem_of_mem_erase hq'
        have hq_ne : q ≠ p_d := Finset.ne_of_mem_erase hq'
        rcases Finset.mem_insert.1 hr with rfl | hr'
        · rcases minPair_le inst' st_d.active hne_d hq_mem with heq | hlt
          · exact absurd heq hq_ne
          · exact hlt
        · exact hq_a r hr' q hq_mem
      refine ⟨hocc_disp, hy_eq.le, hst_d1_eq.1 ▸ Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro r hr
        rw [hst_d1_eq.1] at hr
        rcases Finset.mem_insert.1 hr with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr (hq_a r hr' p_d hp_mem)
      · intro r hr q hq hqne
        rw [hst_d1_eq.1] at hr
        rw [hst_d1_eq.2.1] at hq
        rcases Finset.mem_union.1 hq with h1 | h2
        · exact hall_lt r hr q (Finset.mem_filter.1 h1).1
        · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
    · -- `t_a < t_disp`: apply `mech3Fix_single_cascade` to `m = t_disp - t_a ≥ 1`!
      set m := t_disp - t_a
      have hm1 : 1 ≤ m := by omega
      have htd_eq : t_a + m = t_disp := by omega
      obtain ⟨d, j_d, hd_ex, hd_un, hother, hdfit, hbetter, hxy_ex, hmax, hy_le, _, huntouch⟩ :=
        mech3Fix_single_cascade hP hb' hq_a hne_a hmin_a m hm1
          (fun s hs1 hsm ↦ hnonq_after (t_a + s) (by omega) (by omega))
      rw [htd_eq] at hd_ex hd_un hother hdfit hbetter hxy_ex hmax huntouch
      have hnonq_d : ¬ IsQuiescent inst' st_d := hnonq_after t_disp hlt le_rfl
      have hact_d := (augmGreedyTrace_active_and_matching .mech3Fix inst' t_disp).2.1
      have hp_mem : p_d ∈ st_d.active := minPair_mem inst' st_d.active hne_d
      have hp_not_ex : p_d ∉ st_d.examined := (hact_d p_d).1 hp_mem |>.1
      have hp1_eq : p_d.1 = d := by
        by_contra hpne
        apply hnonq_d
        intro r hr q hq'
        have hrp : pairLt inst' r p_d := hother r hr p_d hp_mem hpne
        rcases minPair_le inst' st_d.active hne_d hq' with rfl | hlt'
        · exact hrp
        · exact pairLt_trans inst' hrp hlt'
      have hp_lt_xy : pairLt inst' p_d (x, y) := by
        rcases pairLt_trichotomy inst' p_d (x, y) with hlt' | heq | hgt
        · exact hlt'
        · exact absurd (heq ▸ hxy_ex) hp_not_ex
        · exfalso
          apply hnonq_d
          intro r hr q hq'
          have hrp : pairLt inst' r p_d := by
            rcases hmax r hr with rfl | hlt'
            · exact hgt
            · exact pairLt_trans inst' hlt' hgt
          rcases minPair_le inst' st_d.active hne_d hq' with rfl | hlt'
          · exact hrp
          · exact pairLt_trans inst' hrp hlt'
      have hjd_lt : j_d < j' := by
        rw [← hp_d_spec.1]
        rcases lt_trichotomy j_d p_d.2 with hlt' | heq | hgt
        · exact hlt'
        · exfalso
          have hpeq : p_d = (d, j_d) := Prod.ext hp1_eq heq.symm
          exact hp_not_ex (hpeq ▸ hd_ex)
        · exact absurd ((mech3Fix_examined_pos_prefix hP hb' t_disp).1 d p_d.2 j_d hgt hd_ex)
            (hp1_eq ▸ hp_not_ex)
      refine ⟨(huntouch j' hjd_lt).symm.trans hocc_disp, le_trans hy_le hjd_lt.le,
        hst_d1_eq.1 ▸ Finset.mem_insert_of_mem hxy_ex, ?_, ?_⟩
      · intro r hr
        rw [hst_d1_eq.1] at hr
        rcases Finset.mem_insert.1 hr with rfl | hr'
        · exact Or.inr hp_lt_xy
        · exact hmax r hr'
      · intro r hr q hq hqne
        rw [hst_d1_eq.1] at hr
        rw [hst_d1_eq.2.1] at hq
        rcases Finset.mem_union.1 hq with h1 | h2
        · have hq_er : q ∈ st_d.active.erase p_d := (Finset.mem_filter.1 h1).1
          have hq_ne_d : q.1 ≠ d := hp1_eq ▸ (Finset.mem_filter.1 h1).2
          have hq_act : q ∈ st_d.active := Finset.mem_of_mem_erase hq_er
          rcases Finset.mem_insert.1 hr with rfl | hr'
          · rcases minPair_le inst' st_d.active hne_d hq_act with heq | hlt'
            · exact absurd heq (Finset.ne_of_mem_erase hq_er)
            · exact hlt'
          · exact hother r hr' q hq_act hq_ne_d
        · exact absurd (Finset.mem_filter.1 h2).2.1 hqne
  obtain ⟨hst_a_iStar, hy_le_j', hxy_ex_d1, hmax_d1, hother_d1⟩ := hcascade_d1
  -- Step 4: Deduce `x ≠ iStar`, `pairLt inst' (x, y) (iStar, j'+1)`, `IsQuiescent inst' st_d1`,
  -- and `pairLt inst (x, y) (iStar, jStar)`!
  have hx_ne : x ≠ iStar := fun h ↦
    ((augmGreedyTrace_active_and_matching .mech3Fix inst' t_a).2.1 (x, y)).1
      (hmin_a ▸ minPair_mem inst' st_a.active hne_a) |>.2 j' (h ▸ hst_a_iStar)
  have hj_next_lt : j'.val + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) jStar.isLt
  set j_next : Fin k := ⟨j'.val + 1, hj_next_lt⟩
  have hxy_lt_next : pairLt inst' (x, y) (iStar, j_next) := by
    rcases pairLt_trichotomy inst' (x, y) (iStar, j_next) with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg Prod.fst heq) hx_ne
    · exfalso
      have hre := corollary_reenter hP hb' t_disp iStar j' hj_next_lt hhh_d hne_d hp_d_spec.1
        hocc_disp hp_d_spec.2.1 hp_d_spec.2.2 ⟨(x, y), hxy_ex_d1, hgt⟩
      exact hnever (t_disp + 2) (by omega) j_next hre
  have hq_d1 : IsQuiescent inst' st_d1 := by
    intro r hr q hq
    by_cases hq1 : q.1 = iStar
    · have hq_not_ex : q ∉ st_d1.examined :=
        ((augmGreedyTrace_active_and_matching .mech3Fix inst' (t_disp + 1)).2.1 q).1 hq |>.1
      have hi_j'_ex : (iStar, j') ∈ st_d1.examined :=
        augmGreedyTrace_examined_mono .mech3Fix inst' (Nat.le_succ t_disp)
          ((augmGreedyTrace_active_and_matching .mech3Fix inst' t_disp).2.2 j' iStar hocc_disp)
      have hj'_lt_q2 : j' < q.2 := by
        rcases lt_trichotomy j' q.2 with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hq_eq : q = (iStar, j') := Prod.ext hq1 heq.symm
          exact hq_not_ex (hq_eq ▸ hi_j'_ex)
        · exact absurd ((mech3Fix_examined_pos_prefix hP hb' (t_disp + 1)).1 iStar q.2 j' hgt
            hi_j'_ex) (hq1 ▸ hq_not_ex)
      have hjn_le : j_next ≤ q.2 := Nat.succ_le_of_lt hj'_lt_q2
      have hxy_lt_q : pairLt inst' (x, y) q := by
        rcases eq_or_lt_of_le hjn_le with heq | hlt
        · have hq_eq : q = (iStar, j_next) := Prod.ext hq1 heq.symm
          exact hq_eq.symm ▸ hxy_lt_next
        · exact pairLt_trans inst' hxy_lt_next (hq1 ▸ pairLt_pos_mono hP hb' iStar hlt)
      rcases hmax_d1 r hr with rfl | hlt
      · exact hxy_lt_q
      · exact pairLt_trans inst' hlt hxy_lt_q
    · exact hother_d1 r hr q hq hq1
  have hxy_lt_ijStar : pairLt inst (x, y) (iStar, jStar) := by
    have hj_next_le : j_next ≤ jStar := Nat.succ_le_of_lt hjlt
    have hxy_lt_ijStar' : pairLt inst' (x, y) (iStar, jStar) := by
      rcases eq_or_lt_of_le hj_next_le with rfl | hlt
      · exact hxy_lt_next
      · exact pairLt_trans inst' hxy_lt_next (pairLt_pos_mono hP hb' iStar hlt)
    exact pairLt_of_update_right_eq hP b hinc hx_ne hxy_lt_ijStar'
  -- Step 5: By Observation 1, `(x, y)` is examined under `b` and popped from quiescent `t₀`.
  have hiStar_a : ∀ r : Fin k, r < y → st_a.occ r ≠ some iStar := by
    intro r hr h'
    have := (augmGreedyTrace_active_and_matching .mech3Fix inst' t_a).1 r j' iStar h' hst_a_iStar
    exact absurd (lt_of_lt_of_le hr hy_le_j') (this ▸ lt_irrefl r)
  have hxy_ex_b : (x, y) ∈ (augmGreedyFinal .mech3Fix inst).examined :=
    observation_pigeon hP hb hinc hocc_b hq_a hne_a hmin_a hx_ne hiStar_a hxy_lt_ijStar
  obtain ⟨t₀, ht₀_lt, hhh_0, hne_0, hmin_0, _⟩ :=
    exists_pop_step_of_mem_examined .mech3Fix inst hxy_ex_b
  have hq_0 : IsQuiescent inst (augmGreedyTrace .mech3Fix inst t₀) := by
    by_contra hnq0
    obtain ⟨t_q, htq_le, hq_q, hnonq_q⟩ := exists_last_quiescent inst t₀
    have htq_lt : t_q < t₀ := by
      rcases eq_or_lt_of_le htq_le with rfl | hlt
      · exact absurd hq_q hnq0
      · exact hlt
    have hne_q := active_nonempty_of_lt_not_halted inst htq_lt hhh_0
    set p_q := minPair inst (augmGreedyTrace .mech3Fix inst t_q).active hne_q
    set m := t₀ - t_q
    have ht0_eq : t_q + m = t₀ := by omega
    obtain ⟨d, j_d, hd_ex, _, hother_0, _, _, hpq_ex, hmax_0, _, hocc_q_d, _⟩ :=
      mech3Fix_single_cascade hP hb hq_q hne_q rfl m (by omega)
        (fun s hs1 hsm ↦ hnonq_q (t_q + s) (by omega) (by omega))
    rw [ht0_eq] at hd_ex hother_0 hpq_ex hmax_0
    set st_0 := augmGreedyTrace .mech3Fix inst t₀
    have hxy_act_0 : (x, y) ∈ st_0.active := hmin_0 ▸ minPair_mem inst st_0.active hne_0
    have hxy_not_ex_0 : (x, y) ∉ st_0.examined :=
      ((augmGreedyTrace_active_and_matching .mech3Fix inst t₀).2.1 (x, y)).1 hxy_act_0 |>.1
    have hx_eq_d : x = d := by
      by_contra hne_xd
      apply hnq0
      intro r hr q hq'
      have hrp : pairLt inst r (x, y) := hother_0 r hr (x, y) hxy_act_0 hne_xd
      rcases minPair_le inst st_0.active hne_0 hq' with rfl | hlt'
      · rw [hmin_0]; exact hrp
      · rw [hmin_0] at hlt'; exact pairLt_trans inst hrp hlt'
    subst hx_eq_d
    have hxy_lt_pq : pairLt inst (x, y) p_q := by
      rcases pairLt_trichotomy inst (x, y) p_q with hlt' | heq | hgt
      · exact hlt'
      · exact absurd (heq ▸ hpq_ex) hxy_not_ex_0
      · exfalso
        apply hnq0
        intro r hr q hq'
        have hrp : pairLt inst r (x, y) := by
          rcases hmax_0 r hr with rfl | hlt'
          · exact hgt
          · exact pairLt_trans inst hlt' hgt
        rcases minPair_le inst st_0.active hne_0 hq' with rfl | hlt'
        · rw [hmin_0]; exact hrp
        · rw [hmin_0] at hlt'; exact pairLt_trans inst hrp hlt'
    have hjd_lt_y : j_d < y := by
      rcases lt_trichotomy j_d y with hlt' | rfl | hgt
      · exact hlt'
      · exact absurd hd_ex hxy_not_ex_0
      · exact absurd ((mech3Fix_examined_pos_prefix hP hb t₀).1 x y j_d hgt hd_ex) hxy_not_ex_0
    -- Apply `canonMatch_pigeonhole` between `st_q` and `st_a`!
    set S_q := Finset.univ.filter fun p ↦ pairLt inst p p_q
    set S'_a := Finset.univ.filter fun p ↦ pairLt inst' p (x, y)
    have hst_q_canon : (augmGreedyTrace .mech3Fix inst t_q).occ = canonMatch P b S_q := by
      refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb t_q S_q ?_ ?_
      · intro r hr
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_q r hr p_q
          (minPair_mem inst (augmGreedyTrace .mech3Fix inst t_q).active hne_q)⟩
      · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
        have hlt' := (Finset.mem_filter.1 hr).2
        rcases minPair_le inst (augmGreedyTrace .mech3Fix inst t_q).active hne_q hr_act with
          rfl | hgt
        · exact pairLt_irrefl inst _ hlt'
        · exact pairLt_asymm inst hlt' hgt
    have hst_a_canon : st_a.occ = canonMatch P b' S'_a := by
      refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb' t_a S'_a ?_ ?_
      · intro r hr
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_a r hr (x, y)
          (hmin_a ▸ minPair_mem inst' st_a.active hne_a)⟩
      · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
        have hlt' := (Finset.mem_filter.1 hr).2
        rcases minPair_le inst' st_a.active hne_a hr_act with rfl | hgt
        · rw [hmin_a] at hlt'; exact pairLt_irrefl inst' _ hlt'
        · rw [hmin_a] at hgt; exact pairLt_asymm inst' hlt' hgt
    have hx_unass_a : ∀ r : Fin k, st_a.occ r ≠ some x :=
      ((augmGreedyTrace_active_and_matching .mech3Fix inst' t_a).2.1 (x, y)).1
        (hmin_a ▸ minPair_mem inst' st_a.active hne_a) |>.2
    exact canonMatch_pigeonhole P b iStar v' S_q S'_a
      (fun u hu r hur ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        pairLt_trans inst ((pairLt_update_ne P b iStar v' hu hx_ne).1 (Finset.mem_filter.1 hur).2)
          hxy_lt_pq⟩)
      (fun u r₁ r₂ hr hr₂ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        pairLt_trans inst' (pairLt_pos_mono hP hb' u hr) (Finset.mem_filter.1 hr₂).2⟩)
      y (fun r hr ↦ hst_a_canon ▸ hiStar_a r hr) hjd_lt_y hx_ne
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, pairLt_pos_mono hP hb' x hjd_lt_y⟩)
      (hst_q_canon ▸ hocc_q_d) (fun r _ ↦ hst_a_canon ▸ hx_unass_a r)
  -- Step 6: Advance under `b` to first quiescent step `t_b1 > t₀` after `(x, y)` is popped!
  have hxy_ex_t01 : (x, y) ∈ (augmGreedyTrace .mech3Fix inst (t₀ + 1)).examined := by
    by_contra hnot
    -- If `t₀` halted instead of examining `(x, y)`, `final_b = st t₀`, contradicting `hxy_ex_b`.
    have hh1 : (augmGreedyTrace .mech3Fix inst (t₀ + 1)).halted = true := by
      change (augmGreedyStep .mech3Fix inst (augmGreedyTrace .mech3Fix inst t₀)).halted = true
      change (x, y) ∉ (augmGreedyStep .mech3Fix inst
        (augmGreedyTrace .mech3Fix inst t₀)).examined at hnot
      cases hj : (augmGreedyTrace .mech3Fix inst t₀).occ y with
      | none =>
        by_cases hfit : inst.size x ≤ (augmGreedyTrace .mech3Fix inst t₀).remCap
        · rw [augmGreedyStep_none_fit .mech3Fix inst hhh_0 hne_0 hmin_0 hj hfit] at hnot
          exact absurd (Finset.mem_insert_self _ _) hnot
        · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhh_0 hne_0 hmin_0 hj hfit rfl]
      | some ip =>
        by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied
            (augmGreedyTrace .mech3Fix inst t₀).remCap (inst.size x) (inst.size ip)
        · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst x ip y
          · rw [augmGreedyStep_some_replace .mech3Fix inst hhh_0 hne_0 hmin_0 hj hfit hrep] at hnot
            exact absurd (Finset.mem_insert_self _ _) hnot
          · rw [augmGreedyStep_some_reject .mech3Fix inst hhh_0 hne_0 hmin_0 hj hfit hrep] at hnot
            exact absurd (Finset.mem_insert_self _ _) hnot
        · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhh_0 hne_0 hmin_0 hj hfit rfl]
    have heq := augmGreedyTrace_eq_of_halted .mech3Fix inst hh1 (Nat.succ_le_of_lt ht₀_lt)
    exact hnot (heq ▸ hxy_ex_b)
  obtain ⟨t_b1, htb1_gt, hq_b1, hxy_ex_b1, hmax_b1⟩ :=
    mech3Fix_first_quiescent_after hP hb hq_0 hhh_0 hne_0 hmin_0 hxy_ex_t01
  -- Step 7: Show `SyncStates iStar (st t_b1) st_d1` via `canonMatch_eq_of_unassigned_iStar`!
  set st_b1 := augmGreedyTrace .mech3Fix inst t_b1
  set S_b1 := Finset.univ.filter fun p ↦ p = (x, y) ∨ pairLt inst p (x, y)
  set S'_d1 := Finset.univ.filter fun p ↦ p = (x, y) ∨ pairLt inst' p (x, y)
  have hst_b1_canon : st_b1.occ = canonMatch P b S_b1 := by
    refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb t_b1 S_b1 ?_ ?_
    · intro r hr; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax_b1 r hr⟩
    · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
      have hxy_lt := hq_b1 (x, y) hxy_ex_b1 r hr_act
      rcases (Finset.mem_filter.1 hr).2 with rfl | hlt
      · exact pairLt_irrefl inst _ hxy_lt
      · exact pairLt_asymm inst hlt hxy_lt
  have hst_d1_canon : st_d1.occ = canonMatch P b' S'_d1 := by
    refine mech3Fix_occ_eq_canonMatch_of_quiescent hP hb' (t_disp + 1) S'_d1 ?_ ?_
    · intro r hr; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax_d1 r hr⟩
    · refine Finset.disjoint_left.2 fun r hr hr_act ↦ ?_
      have hxy_lt := hq_d1 (x, y) hxy_ex_d1 r hr_act
      rcases (Finset.mem_filter.1 hr).2 with rfl | hlt
      · exact pairLt_irrefl inst' _ hxy_lt
      · exact pairLt_asymm inst' hlt hxy_lt
  have hocc_sync : st_b1.occ = st_d1.occ := by
    rw [hst_b1_canon, hst_d1_canon]
    refine canonMatch_eq_of_unassigned_iStar P b iStar v' hinc S_b1 S'_d1 ?_ ?_
      (fun r ↦ hst_d1_canon ▸ hdisp_next r)
    · intro u hu r
      simp only [S_b1, S'_d1, Finset.mem_filter, Finset.mem_univ, true_and]
      have heqv := pairLt_update_ne P b iStar v' (p := (u, r)) (q := (x, y)) hu hx_ne
      exact or_congr_right heqv.symm
    · intro r hr
      simp only [S_b1, S'_d1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with heq | hlt
      · exact absurd (congrArg Prod.fst heq).symm hx_ne
      · exact Or.inr (pairLt_update_of_left_eq hP b hinc hx_ne hlt)
  have hrem_sync : st_b1.remCap = st_d1.remCap := by
    have h1 := augmGreedyTrace_remCap_add_usedCapacity .mech3Fix inst t_b1
    have h2 := augmGreedyTrace_remCap_add_usedCapacity .mech3Fix inst' (t_disp + 1)
    have hused : usedCapacity inst st_b1.occ = usedCapacity inst' st_d1.occ := by
      rw [hocc_sync]; rfl
    have hcap : inst.cap = inst'.cap := rfl
    linarith
  have hsync_init : SyncStates iStar st_b1 st_d1 := by
    refine ⟨hocc_sync, hrem_sync, fun r ↦ hocc_sync ▸ hdisp_next r, fun u hu r ↦ ?_⟩
    by_cases hass : ∃ j₁, st_b1.occ j₁ = some u
    · obtain ⟨j₁, hj₁⟩ := hass
      have hj₁' : st_d1.occ j₁ = some u := hocc_sync ▸ hj₁
      constructor <;> intro hmem
      · rcases lt_trichotomy r j₁ with hlt | rfl | hgt
        · exact (mech3Fix_examined_pos_prefix hP hb' (t_disp + 1)).1 u r j₁ hlt
            ((augmGreedyTrace_active_and_matching .mech3Fix inst' (t_disp + 1)).2.2 j₁ u hj₁')
        · exact (augmGreedyTrace_active_and_matching .mech3Fix inst' (t_disp + 1)).2.2 r u hj₁'
        · exact absurd hmem ((mech3Fix_examined_pos_prefix hP hb t_b1).2 u j₁ r hj₁ hgt)
      · rcases lt_trichotomy r j₁ with hlt | rfl | hgt
        · exact (mech3Fix_examined_pos_prefix hP hb t_b1).1 u r j₁ hlt
            ((augmGreedyTrace_active_and_matching .mech3Fix inst t_b1).2.2 j₁ u hj₁)
        · exact (augmGreedyTrace_active_and_matching .mech3Fix inst t_b1).2.2 r u hj₁
        · exact absurd hmem ((mech3Fix_examined_pos_prefix hP hb' (t_disp + 1)).2 u j₁ r hj₁' hgt)
    · push Not at hass
      have hass' : ∀ j₁, st_d1.occ j₁ ≠ some u := fun j₁ ↦ hocc_sync ▸ hass j₁
      constructor <;> intro hmem
      · by_contra hnot
        have hact' : (u, r) ∈ st_d1.active :=
          ((augmGreedyTrace_active_and_matching .mech3Fix inst' (t_disp + 1)).2.1 (u, r)).2
            ⟨hnot, hass'⟩
        have hlt' := hq_d1 (x, y) hxy_ex_d1 (u, r) hact'
        have hlt : pairLt inst (x, y) (u, r) := (pairLt_update_ne P b iStar v' hx_ne hu).1 hlt'
        rcases hmax_b1 (u, r) hmem with heq | hgt
        · exact pairLt_irrefl inst _ (heq ▸ hlt)
        · exact pairLt_asymm inst hgt hlt
      · by_contra hnot
        have hact : (u, r) ∈ st_b1.active :=
          ((augmGreedyTrace_active_and_matching .mech3Fix inst t_b1).2.1 (u, r)).2 ⟨hnot, hass⟩
        have hlt := hq_b1 (x, y) hxy_ex_b1 (u, r) hact
        have hlt' : pairLt inst' (x, y) (u, r) := (pairLt_update_ne P b iStar v' hx_ne hu).2 hlt
        rcases hmax_d1 (u, r) hmem with heq | hgt
        · exact pairLt_irrefl inst' _ (heq ▸ hlt')
        · exact pairLt_asymm inst' hgt hlt'
  -- Step 8: Under `b`, find the first step `t_1 ≥ t_b1` where `iStar` is assigned at `t_1 + 1`.
  have hex_ass_b : ∃ m : ℕ, ∃ r : Fin k,
      (augmGreedyTrace .mech3Fix inst (t_b1 + m)).occ r = some iStar := by
    refine ⟨n * k + 1, jStar, ?_⟩
    rw [augmGreedyTrace_eq_of_halted .mech3Fix inst (augmGreedyFinal_halted .mech3Fix inst)
      (Nat.le_add_left _ _)]
    exact hocc_b
  set m₁ := Nat.find hex_ass_b
  have hm₁_spec : ∃ r : Fin k, (augmGreedyTrace .mech3Fix inst (t_b1 + m₁)).occ r = some iStar :=
    Nat.find_spec hex_ass_b
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    obtain ⟨r, hr⟩ := hm₁_spec
    rw [hm0, Nat.add_zero] at hr
    exact hsync_init.2.2.1 r hr
  set t₁ := t_b1 + (m₁ - 1)
  have ht₁_ge : t_b1 ≤ t₁ := Nat.le_add_right _ _
  have ht₁_succ : t₁ + 1 = t_b1 + m₁ := by omega
  have hi_unass_le_t1 : ∀ t, t_b1 ≤ t → t ≤ t₁ → ∀ r,
      (augmGreedyTrace .mech3Fix inst t).occ r ≠ some iStar := by
    intro t ht1 ht2 r hr
    have hlt : t - t_b1 < m₁ := by omega
    have heq : t_b1 + (t - t_b1) = t := by omega
    exact Nat.find_min hex_ass_b hlt ⟨r, heq.symm ▸ hr⟩
  obtain ⟨r₁, hr₁_occ⟩ := hm₁_spec
  rw [← ht₁_succ] at hr₁_occ
  -- Analyze step `t₁ → t₁ + 1` under `b`: it pops `(iStar, r₁)` and assigns `iStar` to `r₁`!
  set st_t1 := augmGreedyTrace .mech3Fix inst t₁
  have hhh_t1 : st_t1.halted = false := by
    cases h : st_t1.halted with
    | false => rfl
    | true =>
      have : (augmGreedyTrace .mech3Fix inst (t₁ + 1)).occ r₁ = st_t1.occ r₁ :=
        congrArg (fun s ↦ s.occ r₁) (augmGreedyStep_of_halted .mech3Fix inst h)
      exact absurd (this.symm.trans hr₁_occ) (hi_unass_le_t1 t₁ ht₁_ge le_rfl r₁)
  have hne_t1 : st_t1.active.Nonempty := by
    by_contra hemp
    have : (augmGreedyTrace .mech3Fix inst (t₁ + 1)).occ r₁ = st_t1.occ r₁ := by
      change (augmGreedyStep .mech3Fix inst st_t1).occ r₁ = st_t1.occ r₁
      rw [augmGreedyStep_of_empty .mech3Fix inst hhh_t1 hemp]
    exact absurd (this.symm.trans hr₁_occ) (hi_unass_le_t1 t₁ ht₁_ge le_rfl r₁)
  have ht1_step_spec :
      minPair inst st_t1.active hne_t1 = (iStar, r₁) ∧
      P.size iStar ≤ st_t1.remCap ∧
      (st_t1.occ r₁ = none ∨ ∃ ip₁, st_t1.occ r₁ = some ip₁ ∧ agentBetter P b iStar ip₁) := by
    set p₁ := minPair inst st_t1.active hne_t1
    have hnot_pre : st_t1.occ r₁ ≠ some iStar := hi_unass_le_t1 t₁ ht₁_ge le_rfl r₁
    change (augmGreedyStep .mech3Fix inst st_t1).occ r₁ = some iStar at hr₁_occ
    have hp1_def : minPair inst st_t1.active hne_t1 = p₁ := rfl
    cases hj : st_t1.occ p₁.2 with
    | none =>
      by_cases hfit : inst.size p₁.1 ≤ st_t1.remCap
      · rw [augmGreedyStep_none_fit .mech3Fix inst hhh_t1 hne_t1 hp1_def hj hfit] at hr₁_occ
        dsimp only at hr₁_occ
        by_cases hjeq : r₁ = p₁.2
        · rw [hjeq, Function.update_self] at hr₁_occ
          have hi : p₁.1 = iStar := Option.some.inj hr₁_occ
          exact ⟨Prod.ext hi hjeq.symm, hi ▸ hfit, Or.inl (hjeq.symm ▸ hj)⟩
        · rw [Function.update_of_ne hjeq] at hr₁_occ; exact absurd hr₁_occ hnot_pre
      · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhh_t1 hne_t1 hp1_def hj hfit rfl]
          at hr₁_occ
        exact absurd hr₁_occ hnot_pre
    | some ip =>
      by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st_t1.remCap (inst.size p₁.1)
          (inst.size ip)
      · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p₁.1 ip p₁.2
        · rw [augmGreedyStep_some_replace .mech3Fix inst hhh_t1 hne_t1 hp1_def hj hfit hrep]
            at hr₁_occ
          dsimp only at hr₁_occ
          by_cases hjeq : r₁ = p₁.2
          · rw [hjeq, Function.update_self] at hr₁_occ
            have hi : p₁.1 = iStar := Option.some.inj hr₁_occ
            refine ⟨Prod.ext hi hjeq.symm, hi ▸ hfit, Or.inr ⟨ip, hjeq.symm ▸ hj, ?_⟩⟩
            exact hi ▸ (mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p₁.2)).1 hrep
          · rw [Function.update_of_ne hjeq] at hr₁_occ; exact absurd hr₁_occ hnot_pre
        · rw [augmGreedyStep_some_reject .mech3Fix inst hhh_t1 hne_t1 hp1_def hj hfit hrep]
            at hr₁_occ
          exact absurd hr₁_occ hnot_pre
      · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhh_t1 hne_t1 hp1_def hj hfit rfl]
          at hr₁_occ
        exact absurd hr₁_occ hnot_pre
  obtain ⟨hmin_t1, hfit_t1, hocc_t1⟩ := ht1_step_spec
  -- Show `(iStar, r₁) ∉ st_d1.examined` (since `j' < r₁`)!
  have hr1_not_ex_d1 : (iStar, r₁) ∉ st_d1.examined := by
    intro hmem
    obtain ⟨u, hu, hbu⟩ := mech3Fix_examined_dominated hP b' (t_disp + 1) (iStar, r₁) hmem
    have hu_ne : u ≠ iStar := fun h ↦ hdisp_next r₁ (h ▸ hu)
    have hbet_u' : agentBetter P b' u iStar := by
      rcases hbu with rfl | hbet
      · exact absurd rfl hu_ne
      · exact hbet
    have hbet_u : agentBetter P b u iStar := agentBetter_of_update_right P b hinc hu_ne hbet_u'
    have hu_b1 : st_b1.occ r₁ = some u := hocc_sync.symm ▸ hu
    obtain ⟨u₂, hu₂, hbu₂⟩ := mech3Fix_occ_better_mono hP b ht₁_ge hu_b1
    rcases hocc_t1 with hnone | ⟨ip₁, hip₁, hbet_i⟩
    · rw [hnone] at hu₂; cases hu₂
    · have hu2_eq : u₂ = ip₁ := Option.some.inj (hu₂.symm.trans hip₁)
      subst hu2_eq
      rcases hbu₂ with rfl | hbet_2
      · exact agentBetter_asymm P b hbet_u hbet_i
      · exact agentBetter_asymm P b (agentBetter_trans P b hbet_2 hbet_u) hbet_i
  -- Helper: at `t' ≥ t_disp + 1`, every examined pair precedes every active pair of `iStar`.
  have hnot_cascade_iStar : ∀ s' : ℕ,
      let st' := augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s')
      ∀ r ∈ st'.examined, ∀ q ∈ st'.active, q.1 = iStar → pairLt inst' r q := by
    intro s'
    dsimp only
    by_cases hq' : IsQuiescent inst' (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s'))
    · intro r hr q hq _; exact hq' r hr q hq
    · obtain ⟨t_q, htq_le, hq_q, hnonq_q⟩ := exists_last_quiescent inst' (t_disp + 1 + s')
      have htq_ge : t_disp + 1 ≤ t_q := by
        by_contra hlt
        exact hnonq_q (t_disp + 1) (by omega) (by omega) hq_d1
      have htq_lt : t_q < t_disp + 1 + s' := by
        rcases eq_or_lt_of_le htq_le with rfl | hlt
        · exact absurd hq_q hq'
        · exact hlt
      have hhh_end : (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s')).halted = false := by
        cases h : (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s')).halted with
        | false => rfl
        | true => exact absurd (mech3Fix_quiescent_of_halted hP hb' h) hq'
      have hne_q := active_nonempty_of_lt_not_halted inst' htq_lt hhh_end
      obtain ⟨d, j_d, _, _, hoth, _, _, _, _, _, hocc_q_d, _⟩ :=
        mech3Fix_single_cascade hP hb' hq_q hne_q rfl (t_disp + 1 + s' - t_q) (by omega)
          (fun s hs1 hsm ↦ hnonq_q (t_q + s) (by omega) (by omega))
      have heq_t : t_q + (t_disp + 1 + s' - t_q) = t_disp + 1 + s' := by omega
      rw [heq_t] at hoth
      have hd_ne : d ≠ iStar := fun h ↦ hnever t_q (by omega) j_d (h ▸ hocc_q_d)
      intro r hr q hq hq1
      exact hoth r hr q hq (fun h ↦ hd_ne (h.symm.trans hq1))
  -- Step 9: Lockstep induction for all `s' : ℕ`, showing `st' (t_disp + 1 + s')` NEVER halts!
  have hlock : ∀ s' : ℕ,
      let st' := augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s')
      (∃ t, t_b1 ≤ t ∧ t ≤ t₁ ∧ SyncStates iStar (augmGreedyTrace .mech3Fix inst t) st') ∧
      st'.halted = false ∧ (iStar, r₁) ∉ st'.examined := by
    intro s'
    induction s' with
    | zero =>
      exact ⟨⟨t_b1, le_rfl, ht₁_ge, hsync_init⟩, hst_d1_eq.2.2, hr1_not_ex_d1⟩
    | succ s' ih =>
      obtain ⟨⟨t_ex, ht_ge, ht_le, hsync_ex⟩, hhh', hr1_not_ex⟩ := ih
      set st' := augmGreedyTrace .mech3Fix inst' (t_disp + 1 + s')
      -- Take the LARGEST `t ∈ [t_b1, t₁]` with `SyncStates iStar (st t) st'`!
      let Tset := (Finset.range (t₁ + 1)).filter fun t ↦
        t_b1 ≤ t ∧ SyncStates iStar (augmGreedyTrace .mech3Fix inst t) st'
      have hTne : Tset.Nonempty :=
        ⟨t_ex, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ht_le), ht_ge, hsync_ex⟩⟩
      set t := Tset.max' hTne
      have ht_mem := Finset.mem_filter.1 (Tset.max'_mem hTne)
      have ht_le1 : t ≤ t₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht_mem.1)
      have ht_ge1 : t_b1 ≤ t := ht_mem.2.1
      have hsync : SyncStates iStar (augmGreedyTrace .mech3Fix inst t) st' := ht_mem.2.2
      have ht_max : ∀ t', t_b1 ≤ t' → t' ≤ t₁ →
          SyncStates iStar (augmGreedyTrace .mech3Fix inst t') st' → t' ≤ t := fun t' h1 h2 h3 ↦
        Tset.le_max' t' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h2), h1, h3⟩)
      set st := augmGreedyTrace .mech3Fix inst t
      have hr1_act' : (iStar, r₁) ∈ st'.active :=
        ((augmGreedyTrace_active_and_matching .mech3Fix inst' (t_disp + 1 + s')).2.1
          (iStar, r₁)).2 ⟨hr1_not_ex, fun r ↦ hsync.1 ▸ hsync.2.2.1 r⟩
      have hne' : st'.active.Nonempty := ⟨(iStar, r₁), hr1_act'⟩
      set p' := minPair inst' st'.active hne'
      have hhh_t : st.halted = false := not_halted_of_le inst ht_le1 hhh_t1
      -- Helper: if `t < t₁`, then `st.active.Nonempty` and `(minPair inst st.active).1 ≠ iStar`!
      have ht_lt_min_ne : t < t₁ → ∃ hne_t : st.active.Nonempty,
          (minPair inst st.active hne_t).1 ≠ iStar := by
        intro hlt
        have hne_t : st.active.Nonempty := active_nonempty_of_lt_not_halted inst hlt hhh_t1
        refine ⟨hne_t, fun hpi ↦ ?_⟩
        -- If `minPair.1 = iStar` and `t < t₁`, then step `t → t+1` is a rejected-`iStar` no-op.
        set pb := minPair inst st.active hne_t
        have hh_next := not_halted_of_le inst (Nat.succ_le_of_lt hlt) hhh_t1
        have hun_next : ∀ r, (augmGreedyTrace .mech3Fix inst (t + 1)).occ r ≠ some iStar :=
          hi_unass_le_t1 (t + 1) (by omega) (Nat.succ_le_of_lt hlt)
        have hsync_next : SyncStates iStar (augmGreedyTrace .mech3Fix inst (t + 1)) st' := by
          have hnoop : (augmGreedyTrace .mech3Fix inst (t + 1)).occ = st.occ ∧
              (augmGreedyTrace .mech3Fix inst (t + 1)).remCap = st.remCap ∧
              (augmGreedyTrace .mech3Fix inst (t + 1)).examined = insert pb st.examined := by
            change (augmGreedyStep .mech3Fix inst st).occ = _ ∧
              (augmGreedyStep .mech3Fix inst st).remCap = _ ∧
              (augmGreedyStep .mech3Fix inst st).examined = _
            change (augmGreedyStep .mech3Fix inst st).halted = false at hh_next
            have hun_p : (augmGreedyStep .mech3Fix inst st).occ pb.2 ≠ some iStar := hun_next pb.2
            have hpb_def : minPair inst st.active hne_t = pb := rfl
            cases hj : st.occ pb.2 with
            | none =>
              by_cases hfit : inst.size pb.1 ≤ st.remCap
              · rw [augmGreedyStep_none_fit .mech3Fix inst hhh_t hne_t hpb_def hj hfit] at hun_p
                dsimp only at hun_p
                rw [Function.update_self, hpi] at hun_p
                exact absurd rfl hun_p
              · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhh_t hne_t hpb_def hj hfit rfl]
                  at hh_next
                cases hh_next
            | some ip =>
              by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size pb.1)
                  (inst.size ip)
              · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst pb.1 ip pb.2
                · rw [augmGreedyStep_some_replace .mech3Fix inst hhh_t hne_t hpb_def hj hfit hrep]
                    at hun_p
                  dsimp only at hun_p
                  rw [Function.update_self, hpi] at hun_p
                  exact absurd rfl hun_p
                · rw [augmGreedyStep_some_reject .mech3Fix inst hhh_t hne_t hpb_def hj hfit hrep]
                  exact ⟨rfl, rfl, rfl⟩
              · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhh_t hne_t hpb_def hj hfit rfl]
                  at hh_next
                cases hh_next
          refine ⟨hnoop.1.trans hsync.1, hnoop.2.1.trans hsync.2.1, hun_next, fun u hu r ↦ ?_⟩
          rw [hnoop.2.2, Finset.mem_insert]
          have hne_pb : (u, r) ≠ pb := fun h ↦ hu ((congrArg Prod.fst h).trans hpi)
          simp only [hne_pb, false_or]
          exact hsync.2.2.2 u hu r
        exact absurd (ht_max (t + 1) (by omega) (Nat.succ_le_of_lt hlt) hsync_next) (by omega)
      by_cases hp'1 : p'.1 = iStar
      · -- Case A: `st'` pops a pair `(iStar, r)`!
        -- First show `st` is quiescent!
        have hq_t : IsQuiescent inst st := by
          rcases eq_or_lt_of_le ht_le1 with hteq | hlt
          · -- At `t = t₁`, `minPair = (iStar, r₁)` while `iStar` was unassigned since `t_b1`.
            dsimp only [st]
            rw [hteq]
            by_contra hnq1
            obtain ⟨t_q, htq_le, hq_q, hnonq_q⟩ := exists_last_quiescent inst t₁
            have htq_ge_b1 : t_b1 ≤ t_q := by
              by_contra hlt_b1
              exact hnonq_q t_b1 (by omega) ht₁_ge hq_b1
            have htq_lt : t_q < t₁ := by
              rcases eq_or_lt_of_le htq_le with rfl | hlt'
              · exact absurd hq_q hnq1
              · exact hlt'
            have hne_q := active_nonempty_of_lt_not_halted inst htq_lt hhh_t1
            obtain ⟨d', j_d', _, _, hoth', _, _, _, _, _, hocc_q_d', _⟩ :=
              mech3Fix_single_cascade hP hb hq_q hne_q rfl (t₁ - t_q) (by omega)
                (fun s hs1 hsm ↦ hnonq_q (t_q + s) (by omega) (by omega))
            have heq' : t_q + (t₁ - t_q) = t₁ := by omega
            rw [heq'] at hoth'
            have hd'_ne : d' ≠ iStar := fun h ↦
              hi_unass_le_t1 t_q htq_ge_b1 htq_le j_d' (h ▸ hocc_q_d')
            apply hnq1
            intro r hr q hq''
            have hrp : pairLt inst r (iStar, r₁) :=
              hoth' r hr (iStar, r₁) (hmin_t1 ▸ minPair_mem inst st_t1.active hne_t1) hd'_ne.symm
            rcases minPair_le inst st_t1.active hne_t1 hq'' with rfl | hlt'
            · rw [hmin_t1]; exact hrp
            · rw [hmin_t1] at hlt'; exact pairLt_trans inst hrp hlt'
          · -- At `t < t₁`, `p_b = minPair inst st.active` has `p_b.1 ≠ iStar`!
            obtain ⟨hne_t, hpb_ne⟩ := ht_lt_min_ne hlt
            set pb := minPair inst st.active hne_t
            by_contra hnq_t
            obtain ⟨t_q, htq_le, hq_q, hnonq_q⟩ := exists_last_quiescent inst t
            have htq_ge_b1 : t_b1 ≤ t_q := by
              by_contra hlt_b1
              exact hnonq_q t_b1 (by omega) ht_ge1 hq_b1
            have htq_lt : t_q < t := by
              rcases eq_or_lt_of_le htq_le with rfl | hlt'
              · exact absurd hq_q hnq_t
              · exact hlt'
            have hhh_q := not_halted_of_le inst htq_le hhh_t
            have hne_q := active_nonempty_of_lt_not_halted inst htq_lt hhh_t
            set p_q := minPair inst (augmGreedyTrace .mech3Fix inst t_q).active hne_q
            obtain ⟨d', _, _, _, hoth', _, _, hpq_ex, hmax', _, _, _⟩ :=
              mech3Fix_single_cascade hP hb hq_q hne_q rfl (t - t_q) (by omega)
                (fun s hs1 hsm ↦ hnonq_q (t_q + s) (by omega) (by omega))
            have heq' : t_q + (t - t_q) = t := by omega
            rw [heq'] at hoth' hpq_ex hmax'
            -- `p_q` started a replacement cascade at `t_q ≥ t_b1`, so `p_q.1 ≠ iStar`!
            have hpq_ne_iStar : p_q.1 ≠ iStar := by
              intro hpeq
              -- At `t_q + 1`, `p_q.1` is assigned to `p_q.2` because `t_q + 1` is non-quiescent!
              have hnq_1 := hnonq_q (t_q + 1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt htq_lt)
              have hun_1 := hi_unass_le_t1 (t_q + 1) (by omega) (by omega) p_q.2
              set st_q := augmGreedyTrace .mech3Fix inst t_q
              change ¬ IsQuiescent inst (augmGreedyStep .mech3Fix inst st_q) at hnq_1
              change (augmGreedyStep .mech3Fix inst st_q).occ p_q.2 ≠ some iStar at hun_1
              have hpq_def : minPair inst st_q.active hne_q = p_q := rfl
              cases hj : st_q.occ p_q.2 with
              | none =>
                by_cases hfit : inst.size p_q.1 ≤ st_q.remCap
                · rw [augmGreedyStep_none_fit .mech3Fix inst hhh_q hne_q hpq_def hj hfit] at hun_1
                  dsimp only at hun_1
                  rw [Function.update_self, hpeq] at hun_1
                  exact hun_1 rfl
                · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhh_q hne_q hpq_def hj hfit rfl]
                    at hnq_1
                  exact hnq_1 hq_q
              | some ip =>
                by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st_q.remCap (inst.size p_q.1)
                    (inst.size ip)
                · by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p_q.1 ip p_q.2
                  · rw [augmGreedyStep_some_replace .mech3Fix inst hhh_q hne_q hpq_def hj hfit hrep]
                      at hun_1
                    dsimp only at hun_1
                    rw [Function.update_self, hpeq] at hun_1
                    exact hun_1 rfl
                  · rw [augmGreedyStep_some_reject .mech3Fix inst hhh_q hne_q hpq_def hj hfit hrep]
                      at hnq_1
                    apply hnq_1
                    intro r hr q hq''
                    rcases Finset.mem_insert.1 hr with rfl | hr'
                    · rcases minPair_le inst st_q.active hne_q (Finset.mem_of_mem_erase hq'') with
                        heq | hlt''
                      · exact absurd heq (Finset.ne_of_mem_erase hq'')
                      · exact hlt''
                    · exact hq_q r hr' q (Finset.mem_of_mem_erase hq'')
                · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhh_q hne_q hpq_def hj hfit rfl]
                    at hnq_1
                  exact hnq_1 hq_q
            have hpb_lt_pq : pairLt inst pb p_q := by
              have hpb_not_ex : pb ∉ st.examined :=
                ((augmGreedyTrace_active_and_matching .mech3Fix inst t).2.1 pb).1
                  (minPair_mem inst st.active hne_t) |>.1
              rcases pairLt_trichotomy inst pb p_q with hlt' | heq | hgt
              · exact hlt'
              · exact absurd (heq ▸ hpq_ex) hpb_not_ex
              · exfalso
                apply hnq_t
                intro r hr q hq''
                have hrp : pairLt inst r pb := by
                  rcases hmax' r hr with rfl | hlt'
                  · exact hgt
                  · exact pairLt_trans inst hlt' hgt
                rcases minPair_le inst st.active hne_t hq'' with rfl | hlt'
                · exact hrp
                · exact pairLt_trans inst hrp hlt'
            have hpb_act' : pb ∈ st'.active :=
              (syncStates_active_iff hsync hpb_ne pb.2).1 (minPair_mem inst st.active hne_t)
            have hp'_lt_pb : pairLt inst' p' pb := by
              rcases minPair_le inst' st'.active hne' hpb_act' with heq | hlt'
              · exact absurd ((congrArg Prod.fst heq).trans hp'1) hpb_ne
              · exact hlt'
            have hpq_ex' : p_q ∈ st'.examined := (hsync.2.2.2 p_q.1 hpq_ne_iStar p_q.2).1 hpq_ex
            have hpq_lt_p' : pairLt inst' p_q p' :=
              hnot_cascade_iStar s' p_q hpq_ex' p' (minPair_mem inst' st'.active hne') hp'1
            have hpb_lt_pq' : pairLt inst' pb p_q :=
              (pairLt_update_ne P b iStar v' hpb_ne hpq_ne_iStar).2 hpb_lt_pq
            exact pairLt_asymm inst' hpq_lt_p' (pairLt_trans inst' hp'_lt_pb hpb_lt_pq')
        -- Since `st` is quiescent and `t ≤ t₁`, `st'.remCap = st.remCap ≥ size iStar`.
        have hrem_ge : P.size iStar ≤ st'.remCap := by
          rw [← hsync.2.1]
          exact le_trans hfit_t1 (mech3Fix_remCap_le_of_quiescent hP hbpos ht_le1 hq_t)
        -- Show `p'.2 ≠ r₁` (otherwise `iStar` would be assigned to `r₁` at `t_disp + 1 + s' + 1`!)
        have hp'2_ne : p'.2 ≠ r₁ := by
          intro hr1_eq
          have hass_next : (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).occ r₁ =
              some iStar := by
            change (augmGreedyStep .mech3Fix inst' st').occ r₁ = some iStar
            have hp'_def : minPair inst' st'.active hne' = p' := rfl
            have hfit' : inst'.size p'.1 ≤ st'.remCap := by
              change P.size p'.1 ≤ st'.remCap; rw [hp'1]; exact hrem_ge
            cases hj : st'.occ p'.2 with
            | none =>
              rw [augmGreedyStep_none_fit .mech3Fix inst' hhh' hne' hp'_def hj hfit']
              dsimp only
              rw [← hr1_eq, Function.update_self, hp'1]
            | some ip₀ =>
              have hip0_b : st.occ r₁ = some ip₀ := (congrFun hsync.1 r₁).trans (hr1_eq ▸ hj)
              obtain ⟨ip₁, hip₁, hbet10⟩ := mech3Fix_occ_better_mono hP b ht_le1 hip0_b
              rcases hocc_t1 with hnone | ⟨ip₁', hip₁', hbet_i⟩
              · rw [hnone] at hip₁; cases hip₁
              · have heqip : ip₁ = ip₁' := Option.some.inj (hip₁.symm.trans hip₁')
                subst heqip
                have hbet_i0 : agentBetter P b iStar ip₀ := by
                  rcases hbet10 with rfl | hbet'
                  · exact hbet_i
                  · exact agentBetter_trans P b hbet_i hbet'
                have hip0_ne : ip₀ ≠ iStar := fun h ↦ hsync.2.2.1 r₁ (h ▸ hip0_b)
                have hbet_i0' : agentBetter P b' iStar ip₀ :=
                  agentBetter_of_update_left P b hinc hip0_ne hbet_i0
                have hrep' : AugmGreedyMode.mech3Fix.replaces inst' p'.1 ip₀ p'.2 :=
                  (mech3Fix_replaces_iff_agentBetter P b' (hP.ctr_pos p'.2)).2 (hp'1 ▸ hbet_i0')
                have hfit_occ' : AugmGreedyMode.mech3Fix.fitsOccupied st'.remCap (inst'.size p'.1)
                    (inst'.size ip₀) := hfit'
                rw [augmGreedyStep_some_replace .mech3Fix inst' hhh' hne' hp'_def hj hfit_occ'
                  hrep']
                dsimp only
                rw [← hr1_eq, Function.update_self, hp'1]
          exact hnever (t_disp + 1 + (s' + 1)) (by omega) r₁ hass_next
        -- Step `s' → s' + 1` is a rejected-`(iStar, p'.2)` no-op keeping `t` synchronized.
        have hnoop' : (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).occ = st'.occ ∧
            (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).remCap = st'.remCap ∧
            (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).examined =
              insert p' st'.examined ∧
            (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).halted = false := by
          have hun' := hnever (t_disp + 1 + (s' + 1)) (by omega) p'.2
          change (augmGreedyStep .mech3Fix inst' st').occ p'.2 ≠ some iStar at hun'
          change (augmGreedyStep .mech3Fix inst' st').occ = _ ∧
            (augmGreedyStep .mech3Fix inst' st').remCap = _ ∧
            (augmGreedyStep .mech3Fix inst' st').examined = _ ∧
            (augmGreedyStep .mech3Fix inst' st').halted = false
          have hp'_def : minPair inst' st'.active hne' = p' := rfl
          have hfit' : inst'.size p'.1 ≤ st'.remCap := by
            change P.size p'.1 ≤ st'.remCap; rw [hp'1]; exact hrem_ge
          cases hj : st'.occ p'.2 with
          | none =>
            rw [augmGreedyStep_none_fit .mech3Fix inst' hhh' hne' hp'_def hj hfit'] at hun'
            dsimp only at hun'
            rw [Function.update_self, hp'1] at hun'
            exact absurd rfl hun'
          | some ip =>
            have hfit_occ' : AugmGreedyMode.mech3Fix.fitsOccupied st'.remCap (inst'.size p'.1)
                (inst'.size ip) := hfit'
            by_cases hrep' : AugmGreedyMode.mech3Fix.replaces inst' p'.1 ip p'.2
            · rw [augmGreedyStep_some_replace .mech3Fix inst' hhh' hne' hp'_def hj hfit_occ' hrep']
                at hun'
              dsimp only at hun'
              rw [Function.update_self, hp'1] at hun'
              exact absurd rfl hun'
            · rw [augmGreedyStep_some_reject .mech3Fix inst' hhh' hne' hp'_def hj hfit_occ' hrep']
              exact ⟨rfl, rfl, rfl, hhh'⟩
        refine ⟨⟨t, ht_ge1, ht_le1, ?_⟩, hnoop'.2.2.2, ?_⟩
        · refine ⟨hsync.1.trans hnoop'.1.symm, hsync.2.1.trans hnoop'.2.1.symm, hsync.2.2.1,
            fun u hu r ↦ ?_⟩
          rw [hnoop'.2.2.1, Finset.mem_insert]
          have hne_p' : (u, r) ≠ p' := fun h ↦ hu ((congrArg Prod.fst h).trans hp'1)
          simp only [hne_p', false_or]
          exact hsync.2.2.2 u hu r
        · rw [hnoop'.2.2.1, Finset.mem_insert]
          rintro (heq | hmem)
          · exact hp'2_ne (congrArg Prod.snd heq).symm
          · exact hr1_not_ex hmem
      · -- Case B: `p'.1 ≠ iStar`! Show `t < t₁`, `pb = p'`, and advance BOTH `t` and `s'` by 1!
        have ht_lt1 : t < t₁ := by
          rcases eq_or_lt_of_le ht_le1 with hteq | hlt
          · exfalso
            have hsync1 : SyncStates iStar st_t1 st' := by
              dsimp only [st] at hsync; rwa [hteq] at hsync
            have hp'_act_b : p' ∈ st_t1.active :=
              (syncStates_active_iff hsync1 hp'1 p'.2).2 (minPair_mem inst' st'.active hne')
            have hir_lt_p' : pairLt inst (iStar, r₁) p' := by
              rcases minPair_le inst st_t1.active hne_t1 hp'_act_b with heq | hlt'
              · rw [hmin_t1] at heq; exact absurd (congrArg Prod.fst heq) hp'1
              · rwa [hmin_t1] at hlt'
            have hir_lt_p'' : pairLt inst' (iStar, r₁) p' :=
              pairLt_update_of_left_eq hP b hinc hp'1 hir_lt_p'
            rcases minPair_le inst' st'.active hne' hr1_act' with heq | hgt
            · exact absurd (congrArg Prod.fst heq).symm hp'1
            · exact pairLt_asymm inst' hir_lt_p'' hgt
          · exact hlt
        obtain ⟨hne_t, hpb_ne⟩ := ht_lt_min_ne ht_lt1
        set pb := minPair inst st.active hne_t
        have hpb_eq_p' : pb = p' := by
          have hp'_act_b : p' ∈ st.active :=
            (syncStates_active_iff hsync hp'1 p'.2).2 (minPair_mem inst' st'.active hne')
          have hpb_act' : pb ∈ st'.active :=
            (syncStates_active_iff hsync hpb_ne pb.2).1 (minPair_mem inst st.active hne_t)
          rcases minPair_le inst st.active hne_t hp'_act_b with heq | hlt1
          · exact heq.symm
          · rcases minPair_le inst' st'.active hne' hpb_act' with heq | hlt2
            · exact heq
            · exact absurd ((pairLt_update_ne P b iStar v' hp'1 hpb_ne).1 hlt2)
                (pairLt_asymm inst hlt1)
        have hh_b_next : (augmGreedyTrace .mech3Fix inst (t + 1)).halted = false :=
          not_halted_of_le inst (Nat.succ_le_of_lt ht_lt1) hhh_t1
        -- Advance both `st` and `st'` on the identical pair `pb = p'` (`p'.1 ≠ iStar`)!
        have hboth : SyncStates iStar (augmGreedyTrace .mech3Fix inst (t + 1))
              (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))) ∧
            (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).halted = false ∧
            (iStar, r₁) ∉ (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (s' + 1))).examined := by
          change (augmGreedyStep .mech3Fix inst st).halted = false at hh_b_next
          change SyncStates iStar (augmGreedyStep .mech3Fix inst st)
              (augmGreedyStep .mech3Fix inst' st') ∧
            (augmGreedyStep .mech3Fix inst' st').halted = false ∧
            (iStar, r₁) ∉ (augmGreedyStep .mech3Fix inst' st').examined
          have hpb_def : minPair inst st.active hne_t = p' := hpb_eq_p'
          have hp'_def : minPair inst' st'.active hne' = p' := rfl
          have hocc_p : st.occ p'.2 = st'.occ p'.2 := congrFun hsync.1 p'.2
          have hrem_eq : st.remCap = st'.remCap := hsync.2.1
          have hsz_eq : inst.size p'.1 = inst'.size p'.1 := rfl
          have hne_ir : (iStar, r₁) ≠ p' := fun h ↦ hp'1 (congrArg Prod.fst h).symm
          cases hj : st.occ p'.2 with
          | none =>
            have hj' : st'.occ p'.2 = none := hocc_p.symm.trans hj
            by_cases hfit : inst.size p'.1 ≤ st.remCap
            · have hfit' : inst'.size p'.1 ≤ st'.remCap := hrem_eq ▸ hsz_eq ▸ hfit
              rw [augmGreedyStep_none_fit .mech3Fix inst hhh_t hne_t hpb_def hj hfit,
                augmGreedyStep_none_fit .mech3Fix inst' hhh' hne' hp'_def hj' hfit']
              refine ⟨⟨by rw [hsync.1], by rw [hrem_eq, hsz_eq], fun r ↦ ?_, fun u hu r ↦ ?_⟩,
                rfl, fun h ↦ by
                  rcases Finset.mem_insert.1 h with heq | hmem
                  · exact hne_ir heq
                  · exact hr1_not_ex hmem⟩
              · dsimp only
                by_cases hr : r = p'.2
                · subst hr; rw [Function.update_self]; exact fun h ↦ hp'1 (Option.some.inj h)
                · rw [Function.update_of_ne hr]; exact hsync.2.2.1 r
              · simp only [Finset.mem_insert, hsync.2.2.2 u hu r]
            · rw [augmGreedyStep_none_fail_stop .mech3Fix inst hhh_t hne_t hpb_def hj hfit rfl]
                at hh_b_next
              cases hh_b_next
          | some ip =>
            have hj' : st'.occ p'.2 = some ip := hocc_p.symm.trans hj
            have hip_ne : ip ≠ iStar := fun h ↦ hsync.2.2.1 p'.2 (h ▸ hj)
            by_cases hfit : AugmGreedyMode.mech3Fix.fitsOccupied st.remCap (inst.size p'.1)
                (inst.size ip)
            · have hfit' : AugmGreedyMode.mech3Fix.fitsOccupied st'.remCap (inst'.size p'.1)
                  (inst'.size ip) := hrem_eq ▸ hsz_eq ▸ hfit
              have hrep_iff : AugmGreedyMode.mech3Fix.replaces inst p'.1 ip p'.2 ↔
                  AugmGreedyMode.mech3Fix.replaces inst' p'.1 ip p'.2 := by
                rw [mech3Fix_replaces_iff_agentBetter P b (hP.ctr_pos p'.2),
                  mech3Fix_replaces_iff_agentBetter P b' (hP.ctr_pos p'.2),
                  agentBetter_update_ne P b iStar v' hp'1 hip_ne]
              by_cases hrep : AugmGreedyMode.mech3Fix.replaces inst p'.1 ip p'.2
              · have hrep' : AugmGreedyMode.mech3Fix.replaces inst' p'.1 ip p'.2 := hrep_iff.1 hrep
                rw [augmGreedyStep_some_replace .mech3Fix inst hhh_t hne_t hpb_def hj hfit hrep,
                  augmGreedyStep_some_replace .mech3Fix inst' hhh' hne' hp'_def hj' hfit' hrep']
                refine ⟨⟨by rw [hsync.1], by rw [hrem_eq]; rfl, fun r ↦ ?_, fun u hu r ↦ ?_⟩,
                  rfl, fun h ↦ by
                    rcases Finset.mem_insert.1 h with heq | hmem
                    · exact hne_ir heq
                    · exact hr1_not_ex hmem⟩
                · dsimp only
                  by_cases hr : r = p'.2
                  · subst hr; rw [Function.update_self]; exact fun h ↦ hp'1 (Option.some.inj h)
                  · rw [Function.update_of_ne hr]; exact hsync.2.2.1 r
                · simp only [Finset.mem_insert, hsync.2.2.2 u hu r]
              · have hrep' : ¬ AugmGreedyMode.mech3Fix.replaces inst' p'.1 ip p'.2 :=
                  fun h ↦ hrep (hrep_iff.2 h)
                rw [augmGreedyStep_some_reject .mech3Fix inst hhh_t hne_t hpb_def hj hfit hrep,
                  augmGreedyStep_some_reject .mech3Fix inst' hhh' hne' hp'_def hj' hfit' hrep']
                refine ⟨⟨hsync.1, hrem_eq, hsync.2.2.1, fun u hu r ↦ ?_⟩, hhh', fun h ↦ by
                  rcases Finset.mem_insert.1 h with heq | hmem
                  · exact hne_ir heq
                  · exact hr1_not_ex hmem⟩
                simp only [Finset.mem_insert, hsync.2.2.2 u hu r]
            · rw [augmGreedyStep_some_fail_stop .mech3Fix inst hhh_t hne_t hpb_def hj hfit rfl]
                at hh_b_next
              cases hh_b_next
        exact ⟨⟨t + 1, by omega, Nat.succ_le_of_lt ht_lt1, hboth.1⟩, hboth.2.1, hboth.2.2⟩
  -- Contradiction: `augmGreedyFinal` has already halted by step `n * k + 1`!
  have hh_not := (hlock (n * k + 1)).2.1
  have hh_yes : (augmGreedyTrace .mech3Fix inst' (t_disp + 1 + (n * k + 1))).halted = true := by
    rw [augmGreedyTrace_eq_of_halted .mech3Fix inst' (augmGreedyFinal_halted .mech3Fix inst')
      (Nat.le_add_left _ _)]
    exact augmGreedyFinal_halted .mech3Fix inst'
  rw [hh_yes] at hh_not
  cases hh_not

end Papers.arxiv_2605_12040

