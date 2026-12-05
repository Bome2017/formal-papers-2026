module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.ContractionMultigraph
public import Papers.arxiv_2607_12890.BasicBounds
public import Papers.arxiv_2607_12890.QuestionOne

/-!
# Section 2.1 (Question 1, Case 3 Subcase I): No Diamond Bracelet (`arXiv:2607.12890v1`)

Formalization of Case 3, Subcase I of Section 2.1 (`\label{eq:z=alpha+1}`, lines 601–656) of
Jorge Lozano, Shahla Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*:
for every finite connected claw-free cubic graph $G \not\cong K_4$ with $T > 0$ triangle units
and no diamond bracelet,
$$Z(G) \le T + D + 1,$$
and hence $Z(G) \le \alpha(G)$ whenever $D > 0$. Also includes the $K_4$ base invariants,
the all-graphs parity of $T$, and the vertex-order form of Lemma `\label{Ncubic}` for $N_m$.

## Main declarations

- `chain_forcing_step`: propagation of zero forcing along a maximal diamond chain.
- `zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_not_hasDiamondBracelet`:
  $Z(G) \le T + D + 1$ when $T > 0$ and `¬ HasDiamondBracelet G`.
- `zeroForcingNumber_le_indepNum_of_pos_of_not_hasDiamondBracelet`:
  $Z(G) \le \alpha(G)$ when $T > 0$, $D > 0$, and `¬ HasDiamondBracelet G`.
- `top_fin4_zeroForcingNumber`, `top_fin4_indepNum`, `even_triangleUnitCount_all`.
- `diamondNecklace_zeroForcingNumber_card`, `diamondNecklace_indepNum_card`.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph
open scoped Graph

section ChainForcing

variable {V : Type*}

private lemma stub_step_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p : V × V}
    (hadj : G.Adj p.1 p.2) (hnot : p.1 ∉ unitOf G hconn hclaw hcubic hnk4 p.2) :
    let q := diamondStubStep hconn hclaw hcubic hnk4 p
    G.Adj q.1 q.2 ∧ q.1 ∉ unitOf G hconn hclaw hcubic hnk4 q.2 ∧
      (¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2) →
        ∃ (hd : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 p.2))
          (hcur : p.2 ∈ diamondTips G (unitOf G hconn hclaw hcubic hnk4 p.2)),
          p.1 = diamondTipExt G hcubic hd hcur ∧
          q = (otherDiamondTip G hcubic hd hcur,
            diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur))) := by
  classical
  set U := unitOf G hconn hclaw hcubic hnk4 p.2
  by_cases hU : IsTriangleUnit G U
  · have hq : diamondStubStep hconn hclaw hcubic hnk4 p = p :=
      @dite_eq_left (IsTriangleUnit G U) (Classical.propDecidable _) hU (V × V) _ _
    rw [hq]
    exact ⟨hadj, hnot, fun hn ↦ absurd hU hn⟩
  · have hd : IsDiamondUnit G U := (unitOf_isUnit hconn hclaw hcubic hnk4 p.2).resolve_left hU
    obtain ⟨hcur, hp1⟩ :=
      (adj_diamondUnit_boundary_iff hcubic hd (mem_unitOf hconn hclaw hcubic hnk4 p.2) hnot).mp
        hadj.symm
    set tipOut := otherDiamondTip G hcubic hd hcur
    set htipOut := otherDiamondTip_mem hcubic hd hcur
    set next := diamondTipExt G hcubic hd htipOut
    have hq : diamondStubStep hconn hclaw hcubic hnk4 p = (tipOut, next) := by
      have h1 : diamondStubStep hconn hclaw hcubic hnk4 p =
          @dite (V × V) (p.2 ∈ diamondTips G U) (Classical.propDecidable _)
            (fun hc ↦ (otherDiamondTip G hcubic hd hc,
              diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hc)))
            (fun _ ↦ p) :=
        @dite_eq_right (IsTriangleUnit G U) (Classical.propDecidable _) hU (V × V) _ _
      rw [h1]
      exact @dite_eq_left (p.2 ∈ diamondTips G U) (Classical.propDecidable _) hcur (V × V) _ _
    have htipOut_not : tipOut ∉ unitOf G hconn hclaw hcubic hnk4 next := by
      intro hm
      have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
      have htip_unit : unitOf G hconn hclaw hcubic hnk4 tipOut = U :=
        unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 ((mem_diamondTips_iff G _ _).mp htipOut).1
      rw [htip_unit] at heq
      apply diamondTipExt_notMem hcubic hd htipOut
      rw (occs := [1]) [heq]
      exact mem_unitOf hconn hclaw hcubic hnk4 next
    rw [hq]
    exact ⟨diamondTipExt_adj hcubic hd htipOut, htipOut_not, fun _ ↦ ⟨hd, hcur, hp1, rfl⟩⟩

private lemma stub_iter_invariant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2) :
    ∀ j : ℕ,
      G.Adj ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).1
          ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2 ∧
        ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).1 ∉
          unitOf G hconn hclaw hcubic hnk4
            ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2 := by
  intro j
  induction j with
  | zero => exact ⟨hadj₀, hnot₀⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hs := stub_step_spec hconn hclaw hcubic hnk4 ih.1 ih.2
    exact ⟨hs.1, hs.2.1⟩

private lemma diamond_forcing_ordered [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {S : Set V} {d : Finset V}
    (hd : IsDiamondUnit G d) {t₁ t₂ h₁ h₂ : V}
    (ht₁_tip : t₁ ∈ diamondTips G d) (ht₂_tip : t₂ ∈ diamondTips G d)
    (hdeq : d = {t₁, t₂, h₁, h₂}) (hnt₁t₂ : ¬ G.Adj t₁ t₂)
    (hadj_t₁h₂ : G.Adj t₁ h₂) (hadj_h₁t₂ : G.Adj h₁ t₂) (hh₁_not_tip : h₁ ∉ diamondTips G d)
    (ht₁_cl : t₁ ∈ G.zeroForcingClosure S)
    (hext_cl : diamondTipExt G hcubic hd ht₁_tip ∈ G.zeroForcingClosure S)
    (hh₁_cl : h₁ ∈ G.zeroForcingClosure S) :
    (d : Set V) ⊆ G.zeroForcingClosure S ∧
      diamondTipExt G hcubic hd ht₂_tip ∈ G.zeroForcingClosure S := by
  have hh₂_cl : h₂ ∈ G.zeroForcingClosure S := by
    refine mem_zeroForcingClosure_of_neighbors ht₁_cl hadj_t₁h₂ fun w hw hwh₂ ↦ ?_
    by_cases hw_d : w ∈ d
    · rw [hdeq] at hw_d
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_d
      rcases hw_d with rfl | rfl | rfl | rfl
      · exact absurd hw (G.loopless.irrefl _)
      · exact absurd hw hnt₁t₂
      · exact hh₁_cl
      · exact absurd rfl hwh₂
    · rw [diamondTipExt_unique hcubic hd ht₁_tip hw_d hw]
      exact hext_cl
  have ht₂_cl : t₂ ∈ G.zeroForcingClosure S := by
    refine mem_zeroForcingClosure_of_neighbors hh₁_cl hadj_h₁t₂ fun w hw hwt₂ ↦ ?_
    have hw_d : w ∈ d := by
      by_contra hw_not
      exact hh₁_not_tip
        ((mem_diamondTips_iff G d h₁).mpr ⟨by rw [hdeq]; simp, w, hw_not, hw⟩)
    rw [hdeq] at hw_d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_d
    rcases hw_d with rfl | rfl | rfl | rfl
    · exact ht₁_cl
    · exact absurd rfl hwt₂
    · exact absurd hw (G.loopless.irrefl _)
    · exact hh₂_cl
  have hd_sub : (d : Set V) ⊆ G.zeroForcingClosure S := by
    intro q hq
    rw [Finset.mem_coe, hdeq] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hext₂_cl : diamondTipExt G hcubic hd ht₂_tip ∈ G.zeroForcingClosure S := by
    refine mem_zeroForcingClosure_of_neighbors ht₂_cl (diamondTipExt_adj hcubic hd ht₂_tip)
      fun w hw hwext ↦ ?_
    by_cases hw_d : w ∈ d
    · exact hd_sub hw_d
    · exact absurd (diamondTipExt_unique hcubic hd ht₂_tip hw_d hw) hwext
  exact ⟨hd_sub, hext₂_cl⟩

private lemma diamond_forcing_prop [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {S : Set V} {d : Finset V}
    (hd : IsDiamondUnit G d) {tipIn hubIn : V}
    (htip : tipIn ∈ diamondTips G d) (hhub : hubIn ∈ diamondHubs G d)
    (htip_cl : tipIn ∈ G.zeroForcingClosure S)
    (hext_cl : diamondTipExt G hcubic hd htip ∈ G.zeroForcingClosure S)
    (hhub_cl : hubIn ∈ G.zeroForcingClosure S) :
    (d : Set V) ⊆ G.zeroForcingClosure S ∧
      diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd htip) ∈
        G.zeroForcingClosure S := by
  classical
  obtain ⟨a, b, c, h, _, _, _, _, _, _, hdeq, htips, hhubs, hnab, _, hadj_ca, hadj_cb,
    hadj_ha, hadj_hb, _, _⟩ := diamondUnit_tips_and_hubs hcubic hd
  have htip_ab : tipIn ∈ ({a, b} : Finset V) := htips ▸ htip
  have hoth_ab : otherDiamondTip G hcubic hd htip ∈ ({a, b} : Finset V) :=
    htips ▸ otherDiamondTip_mem hcubic hd htip
  have hoth_ne := otherDiamondTip_ne hcubic hd htip
  have hhub_ch : hubIn ∈ ({c, h} : Finset V) := hhubs ▸ hhub
  have hc_not_tip : c ∉ diamondTips G d :=
    ((mem_diamondHubs_iff G d c).mp (by rw [hhubs]; simp)).2
  have hh_not_tip : h ∉ diamondTips G d :=
    ((mem_diamondHubs_iff G d h).mp (by rw [hhubs]; simp)).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at htip_ab hoth_ab hhub_ch
  rcases htip_ab with rfl | rfl
  · have hoth_b : otherDiamondTip G hcubic hd htip = b := hoth_ab.resolve_left hoth_ne
    have hdeq1 : d = {tipIn, otherDiamondTip G hcubic hd htip, c, h} := by
      rw [hoth_b]; exact hdeq
    have hdeq2 : d = {tipIn, otherDiamondTip G hcubic hd htip, h, c} := by
      rw [hoth_b, hdeq]; ext q; simp; tauto
    rcases hhub_ch with rfl | rfl
    · exact diamond_forcing_ordered hcubic hd htip (otherDiamondTip_mem hcubic hd htip) hdeq1
        (hoth_b ▸ hnab) hadj_ha.symm (hoth_b ▸ hadj_cb) hc_not_tip htip_cl hext_cl hhub_cl
    · exact diamond_forcing_ordered hcubic hd htip (otherDiamondTip_mem hcubic hd htip) hdeq2
        (hoth_b ▸ hnab) hadj_ca.symm (hoth_b ▸ hadj_hb) hh_not_tip htip_cl hext_cl hhub_cl
  · have hoth_a : otherDiamondTip G hcubic hd htip = a := hoth_ab.resolve_right hoth_ne
    have hn_ba : ¬ G.Adj tipIn a := fun hba ↦ hnab hba.symm
    have hdeq1 : d = {tipIn, otherDiamondTip G hcubic hd htip, c, h} := by
      rw [hoth_a, hdeq]; ext q; simp; tauto
    have hdeq2 : d = {tipIn, otherDiamondTip G hcubic hd htip, h, c} := by
      rw [hoth_a, hdeq]; ext q; simp; tauto
    rcases hhub_ch with rfl | rfl
    · exact diamond_forcing_ordered hcubic hd htip (otherDiamondTip_mem hcubic hd htip) hdeq1
        (hoth_a ▸ hn_ba) hadj_hb.symm (hoth_a ▸ hadj_ca) hc_not_tip htip_cl hext_cl hhub_cl
    · exact diamond_forcing_ordered hcubic hd htip (otherDiamondTip_mem hcubic hd htip) hdeq2
        (hoth_a ▸ hn_ba) hadj_cb.symm (hoth_a ▸ hadj_ha) hh_not_tip htip_cl hext_cl hhub_cl

/-- **Chain forcing propagation**: if all three vertices of `(triOf u).1` lie in
`G.zeroForcingClosure S` and every diamond along `chainDiamonds ... u` contains a hub in `S`,
then every diamond in `chainDiamonds ... u`, `chainPartner ... u`, and the external neighbor of
`chainPartner ... u` all lie in `G.zeroForcingClosure S`. -/
lemma chain_forcing_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {S : Set V}
    (u : TriangleVert G)
    (hu_cl : ((triOf hconn hclaw hcubic hnk4 u).1 : Set V) ⊆ G.zeroForcingClosure S)
    (h_hubs : ∀ d ∈ chainDiamonds hconn hclaw hcubic hnk4 u, ∃ h ∈ diamondHubs G d, h ∈ S) :
    (∀ d ∈ chainDiamonds hconn hclaw hcubic hnk4 u, (d : Set V) ⊆ G.zeroForcingClosure S) ∧
      (chainPartner hconn hclaw hcubic hnk4 u).1 ∈ G.zeroForcingClosure S ∧
      triVertExt G hcubic
        ((mem_triangleUnits_iff G _).mp
          (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)).2)
        (mem_triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)) ∈
          G.zeroForcingClosure S := by
  classical
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  let p₀ := (u.1, triVertExt G hcubic ht hu)
  let seq : ℕ → V × V := fun j ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀
  have hadj₀ : G.Adj p₀.1 p₀.2 := triVertExt_adj hcubic ht hu
  have hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 := by
    intro hm
    have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
    have hu_unit : unitOf G hconn hclaw hcubic hnk4 u.1 =
        (triOf hconn hclaw hcubic hnk4 u).1 := rfl
    rw [hu_unit] at heq
    exact triVertExt_notMem hcubic ht hu
      ((Finset.ext_iff.mp heq _).mpr (mem_unitOf hconn hclaw hcubic hnk4 _))
  have hinv := stub_iter_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  obtain ⟨k, _, _, hno_k, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  have hind : ∀ j ≤ k,
      (seq j).1 ∈ G.zeroForcingClosure S ∧
      (seq j).2 ∈ G.zeroForcingClosure S ∧
      ∀ r < j, (unitOf G hconn hclaw hcubic hnk4 (seq r).2 : Set V) ⊆
        G.zeroForcingClosure S := by
    intro j
    induction j with
    | zero =>
      intro _
      have hu_cl_pt : u.1 ∈ G.zeroForcingClosure S := hu_cl hu
      have hext_cl : p₀.2 ∈ G.zeroForcingClosure S := by
        refine mem_zeroForcingClosure_of_neighbors hu_cl_pt hadj₀ fun w hw hwne ↦ ?_
        by_cases hwt : w ∈ (triOf hconn hclaw hcubic hnk4 u).1
        · exact hu_cl hwt
        · exact absurd (triVertExt_unique hcubic ht hu hwt hw) hwne
      exact ⟨hu_cl_pt, hext_cl, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨_, hj2_cl, hj_diam⟩ := ih (by omega)
      have hj_lt : j < k := by omega
      obtain ⟨hd_j, hcur_j, hp1_j, hq_j⟩ :=
        (stub_step_spec hconn hclaw hcubic hnk4 (hinv j).1 (hinv j).2).2.2 (hno_k j hj_lt)
      set d_j := unitOf G hconn hclaw hcubic hnk4 (seq j).2
      have hd_j_mem : d_j ∈ chainDiamonds hconn hclaw hcubic hnk4 u := by
        rw [hlist, List.mem_ofFn]
        exact ⟨⟨j, hj_lt⟩, rfl⟩
      obtain ⟨hub, hhub_mem, hhub_S⟩ := h_hubs d_j hd_j_mem
      have hext_j_cl : diamondTipExt G hcubic hd_j hcur_j ∈ G.zeroForcingClosure S := by
        rw [← hp1_j]; exact (ih (by omega)).1
      obtain ⟨hd_sub, hnext_cl⟩ := diamond_forcing_prop hcubic hd_j hcur_j hhub_mem hj2_cl
        hext_j_cl (G.subset_zeroForcingClosure S hhub_S)
      have hseq_succ : seq (j + 1) = (otherDiamondTip G hcubic hd_j hcur_j,
          diamondTipExt G hcubic hd_j (otherDiamondTip_mem hcubic hd_j hcur_j)) := by
        dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hq_j
      have hfst_cl : (seq (j + 1)).1 ∈ G.zeroForcingClosure S := by
        rw [hseq_succ]
        exact hd_sub ((mem_diamondTips_iff G d_j _).mp
          (otherDiamondTip_mem hcubic hd_j hcur_j)).1
      have hsnd_cl : (seq (j + 1)).2 ∈ G.zeroForcingClosure S := by
        rw [hseq_succ]; exact hnext_cl
      refine ⟨hfst_cl, hsnd_cl, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
      · exact hj_diam r hr_lt
      · exact hd_sub
  obtain ⟨hk1_cl, hk2_cl, hk_diams⟩ := hind k le_rfl
  refine ⟨fun d hd ↦ ?_, hv_eq.symm ▸ hk2_cl, ?_⟩
  · rw [hlist, List.mem_ofFn] at hd
    obtain ⟨⟨r, hr⟩, rfl⟩ := hd
    exact hk_diams r hr
  · let v := chainPartner hconn hclaw hcubic hnk4 u
    let htv := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v).2
    let hv := mem_triOf hconn hclaw hcubic hnk4 v
    have heq_ext : (seq k).1 = triVertExt G hcubic htv hv := by
      refine triVertExt_unique hcubic htv hv ?_ ?_
      · have hv_unit : (triOf hconn hclaw hcubic hnk4 v).1 =
            unitOf G hconn hclaw hcubic hnk4 (seq k).2 := by
          rw [← hv_eq]
          rfl
        rw [hv_unit]
        exact (hinv k).2
      · have hvk : v.1 = (seq k).2 := hv_eq
        rw [hvk]
        exact (hinv k).1.symm
    rw [← heq_ext]
    exact hk1_cl

end ChainForcing

section ContractionConnectivity

variable {V : Type*}

private lemma triOf_ne_triOf_chainPartner [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (hno_br : ¬ HasDiamondBracelet G)
    (u : TriangleVert G) :
    triOf hconn hclaw hcubic hnk4 u ≠
      triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) := by
  intro heq
  apply hno_br
  refine IsDiamondBraceletChain.hasDiamondBracelet ⟨fun hnil ↦ ?_,
    hconn, hclaw, hcubic, hnk4, u, rfl, congrArg Subtype.val heq.symm, rfl⟩
  obtain ⟨k, _, _, _, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  rw [hnil] at hlist
  have hk0 : 0 = k := by simpa using congrArg List.length hlist
  subst hk0
  simp only [Function.iterate_zero, id_eq] at hv_eq
  have hnot_t := triVertExt_notMem hcubic
    ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
    (mem_triOf hconn hclaw hcubic hnk4 u)
  have hv_mem : (chainPartner hconn hclaw hcubic hnk4 u).1 ∈
      (triOf hconn hclaw hcubic hnk4 u).1 := by
    rw [heq]; exact mem_triOf hconn hclaw hcubic hnk4 _
  rw [hv_eq] at hv_mem
  exact hnot_t hv_mem

private lemma contractionMultigraph_reachable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (t₁ t₂ : triangleUnits G) :
    (contractionMultigraph hconn hclaw hcubic hnk4).Reachable t₁ t₂ := by
  classical
  let M := contractionMultigraph hconn hclaw hcubic hnk4
  let UnitReach : Finset V → Prop := fun U ↦
    ∃ u : TriangleVert G, M.Reachable t₁ (triOf hconn hclaw hcubic hnk4 u) ∧
      (U = (triOf hconn hclaw hcubic hnk4 u).1 ∨
        U ∈ chainDiamonds hconn hclaw hcubic hnk4 u)
  have hstep_adj : ∀ {a b : V}, UnitReach (unitOf G hconn hclaw hcubic hnk4 a) → G.Adj a b →
      UnitReach (unitOf G hconn hclaw hcubic hnk4 b) := by
    intro a b hUa hab
    by_cases heqU : unitOf G hconn hclaw hcubic hnk4 a = unitOf G hconn hclaw hcubic hnk4 b
    · rwa [← heqU]
    have hb_not_Ua : b ∉ unitOf G hconn hclaw hcubic hnk4 a := fun hm ↦
      heqU (unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm).symm
    obtain ⟨u, hreach_u, hu_pos⟩ := hUa
    rcases hu_pos with hU_tri | hU_diam
    · have ha_tri : a ∈ (triOf hconn hclaw hcubic hnk4 u).1 := by
        rw [← hU_tri]; exact mem_unitOf hconn hclaw hcubic hnk4 a
      let ua : TriangleVert G :=
        ⟨a, (triOf hconn hclaw hcubic hnk4 u).1, (triOf hconn hclaw hcubic hnk4 u).2, ha_tri⟩
      have hua_tri : triOf hconn hclaw hcubic hnk4 ua = triOf hconn hclaw hcubic hnk4 u :=
        (triOf_eq_iff hconn hclaw hcubic hnk4 ua _).mpr ha_tri
      have hta := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 ua).2
      have hua_mem := mem_triOf hconn hclaw hcubic hnk4 ua
      have hb_not_ta : b ∉ (triOf hconn hclaw hcubic hnk4 ua).1 := by
        rw [hua_tri, ← hU_tri]; exact hb_not_Ua
      have hb_ext : b = triVertExt G hcubic hta hua_mem :=
        triVertExt_unique hcubic hta hua_mem hb_not_ta hab
      obtain ⟨k, _, _, _, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 ua
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Function.iterate_zero, id_eq] at hv_eq
        have hb_partner : b = (chainPartner hconn hclaw hcubic hnk4 ua).1 :=
          hb_ext.trans hv_eq.symm
        have hlink : M.IsLink s(ua, chainPartner hconn hclaw hcubic hnk4 ua)
            (triOf hconn hclaw hcubic hnk4 ua)
            (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 ua)) :=
          ⟨ua, rfl, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨chainPartner hconn hclaw hcubic hnk4 ua,
          hreach_u.trans (hua_tri ▸ hlink.reachable), Or.inl ?_⟩
        rw [hb_partner]
        rfl
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        refine ⟨ua, hua_tri ▸ hreach_u, Or.inr ?_⟩
        rw [hlist, List.mem_ofFn]
        refine ⟨⟨0, hk_pos⟩, ?_⟩
        simp only [Function.iterate_zero, id_eq, ← hb_ext]
    · obtain ⟨k, _, _, hno_k, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
      rw [hlist, List.mem_ofFn] at hU_diam
      obtain ⟨⟨j, hj⟩, hj_eq⟩ := hU_diam
      dsimp only at hj_eq
      let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
      let hu := mem_triOf hconn hclaw hcubic hnk4 u
      let p₀ := (u.1, triVertExt G hcubic ht hu)
      let seq : ℕ → V × V := fun r ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[r] p₀
      have hadj₀ : G.Adj p₀.1 p₀.2 := triVertExt_adj hcubic ht hu
      have hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 := by
        intro hm
        have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
        have hu_unit : unitOf G hconn hclaw hcubic hnk4 u.1 =
            (triOf hconn hclaw hcubic hnk4 u).1 := rfl
        rw [hu_unit] at heq
        exact triVertExt_notMem hcubic ht hu
          ((Finset.ext_iff.mp heq _).mpr (mem_unitOf hconn hclaw hcubic hnk4 _))
      have hinv := stub_iter_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
      obtain ⟨hd_j, hcur_j, hp1_j, hq_j⟩ :=
        (stub_step_spec hconn hclaw hcubic hnk4 (hinv j).1 (hinv j).2).2.2 (hno_k j hj)
      have ha_in_dj : a ∈ unitOf G hconn hclaw hcubic hnk4 (seq j).2 := by
        rw [hj_eq]; exact mem_unitOf hconn hclaw hcubic hnk4 a
      have hb_not_dj : b ∉ unitOf G hconn hclaw hcubic hnk4 (seq j).2 := by
        rw [hj_eq]; exact hb_not_Ua
      obtain ⟨ha_tip, _⟩ := (adj_diamondUnit_boundary_iff hcubic hd_j ha_in_dj hb_not_dj).mp hab
      have ha_pair : a ∈ ({(seq j).2, otherDiamondTip G hcubic hd_j hcur_j} : Finset V) :=
        diamondTips_eq_pair_of_mem hcubic hd_j hcur_j ▸ ha_tip
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_pair
      rcases ha_pair with rfl | hother
      · have hb_eq : b = (seq j).1 :=
          (diamondTipExt_unique hcubic hd_j hcur_j hb_not_dj hab).trans hp1_j.symm
        rcases j with _ | j'
        · refine ⟨u, hreach_u, Or.inl ?_⟩
          have hb_u : b = u.1 := hb_eq
          rw [hb_u]
          rfl
        · have hj'_lt : j' < k := by omega
          obtain ⟨hd_j', hcur_j', _, hq_j'⟩ :=
            (stub_step_spec hconn hclaw hcubic hnk4 (hinv j').1 (hinv j').2).2.2
              (hno_k j' hj'_lt)
          have hseq_j1 : seq (j' + 1) = (otherDiamondTip G hcubic hd_j' hcur_j',
              diamondTipExt G hcubic hd_j' (otherDiamondTip_mem hcubic hd_j' hcur_j')) := by
            dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hq_j'
          have hb_mem_dj' : b ∈ unitOf G hconn hclaw hcubic hnk4 (seq j').2 := by
            rw [hb_eq, hseq_j1]
            exact ((mem_diamondTips_iff G _ _).mp
              (otherDiamondTip_mem hcubic hd_j' hcur_j')).1
          refine ⟨u, hreach_u, Or.inr ?_⟩
          rw [hlist, List.mem_ofFn]
          exact ⟨⟨j', hj'_lt⟩,
            (unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hb_mem_dj').symm⟩
      · have hseq_succ : seq (j + 1) = (otherDiamondTip G hcubic hd_j hcur_j,
            diamondTipExt G hcubic hd_j (otherDiamondTip_mem hcubic hd_j hcur_j)) := by
          dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hq_j
        have hb_eq : b = (seq (j + 1)).2 := by
          rw [hseq_succ]
          refine diamondTipExt_unique hcubic hd_j (otherDiamondTip_mem hcubic hd_j hcur_j)
            hb_not_dj ?_
          rw [← hother]; exact hab
        by_cases hj1 : j + 1 = k
        · have hb_partner : b = (chainPartner hconn hclaw hcubic hnk4 u).1 := by
            rw [hb_eq, hj1, hv_eq]
          have hlink : M.IsLink s(u, chainPartner hconn hclaw hcubic hnk4 u)
              (triOf hconn hclaw hcubic hnk4 u)
              (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)) :=
            ⟨u, rfl, Or.inl ⟨rfl, rfl⟩⟩
          refine ⟨chainPartner hconn hclaw hcubic hnk4 u, hreach_u.trans hlink.reachable, Or.inl ?_⟩
          rw [hb_partner]
          rfl
        · have hj1_lt : j + 1 < k := by omega
          refine ⟨u, hreach_u, Or.inr ?_⟩
          rw [hlist, List.mem_ofFn]
          exact ⟨⟨j + 1, hj1_lt⟩, by rw [hb_eq]⟩
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
    (by rw [((mem_triangleUnits_iff G t₁.1).mp t₁.2).card_eq]; omega)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp
    (by rw [((mem_triangleUnits_iff G t₂.1).mp t₂.2).card_eq]; omega)
  let u₁ : TriangleVert G := ⟨a₀, t₁.1, t₁.2, ha₀⟩
  have hu₁_tri : triOf hconn hclaw hcubic hnk4 u₁ = t₁ :=
    (triOf_eq_iff hconn hclaw hcubic hnk4 u₁ t₁).mpr ha₀
  have hU_start : UnitReach (unitOf G hconn hclaw hcubic hnk4 a₀) := by
    refine ⟨u₁, hu₁_tri.symm ▸ Graph.Reachable.refl (Set.mem_univ t₁), Or.inl ?_⟩
    rfl
  have hU_walk : ∀ {x y : V}, G.Walk x y →
      UnitReach (unitOf G hconn hclaw hcubic hnk4 x) →
      UnitReach (unitOf G hconn hclaw hcubic hnk4 y) := by
    intro x y p hp
    induction p with
    | nil => exact hp
    | cons hadj _ ih => exact ih (hstep_adj hp hadj)
  obtain ⟨w, hw_reach, hw_pos⟩ := hU_walk (Classical.choice (hconn a₀ b₀)) hU_start
  have hb₀_unit : unitOf G hconn hclaw hcubic hnk4 b₀ = t₂.1 :=
    unitOf_eq_of_mem hconn hclaw hcubic hnk4 hb₀
      (Or.inl ((mem_triangleUnits_iff G t₂.1).mp t₂.2))
  rw [hb₀_unit] at hw_pos
  rcases hw_pos with ht2 | hd2
  · exact (Subtype.ext ht2.symm) ▸ hw_reach
  · exfalso
    have h3 := ((mem_triangleUnits_iff G t₂.1).mp t₂.2).card_eq
    have h4 := (mem_chainDiamonds_isDiamondUnit hconn hclaw hcubic hnk4 w hd2).card_eq
    omega

private lemma exists_walk_of_mem_support {α β : Type*} {M : Graph α β} {x y z : α}
    (p : M.Walk x y) (hz : z ∈ p.support) :
    ∃ q : M.Walk z y, ∀ e ∈ q.edges, e ∈ p.edges := by
  induction p with
  | nil =>
    simp only [Graph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨.nil, by simp⟩
  | cons e h p ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨.cons e h p, fun _ hf ↦ hf⟩
    · obtain ⟨q, hq⟩ := ih hz
      exact ⟨q, fun f hf ↦ by
        rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hq f hf)⟩

private lemma walk_deleteEdges {α β : Type*} {M : Graph α β} {e₀ : β} {x y : α}
    (q : M.Walk x y) (hq : ∀ e ∈ q.edges, e ≠ e₀) :
    Nonempty ((M.deleteEdges {e₀}).Walk x y) := by
  induction q with
  | nil => exact ⟨.nil⟩
  | cons e h q ih =>
    have he : e ≠ e₀ := hq e (by simp)
    obtain ⟨q'⟩ := ih fun f hf ↦ hq f (by simp [hf])
    exact ⟨.cons e ((M.deleteEdges_isLink _ _ _ _).mpr ⟨h, he⟩) q'⟩

private lemma exists_nonbridge_edge_contractionMultigraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : 0 < triangleUnitCount G) (hno_br : ¬ HasDiamondBracelet G) :
    ∃ (u₀ : TriangleVert G),
      let M := contractionMultigraph hconn hclaw hcubic hnk4
      let e₀ := s(u₀, chainPartner hconn hclaw hcubic hnk4 u₀)
      triOf hconn hclaw hcubic hnk4 u₀ ≠
        triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u₀) ∧
      ∀ x y : triangleUnits G, (M.deleteEdges {e₀}).Reachable x y := by
  classical
  let M := contractionMultigraph hconn hclaw hcubic hnk4
  have hreg : M.IsRegularOfDegree 3 :=
    contractionMultigraph_isRegularOfDegree_three hconn hclaw hcubic hnk4 hno_br
  obtain ⟨t_start_set, ht_start_mem⟩ := Finset.card_pos.mp (triangleUnitCount_def G ▸ hT)
  let t_start : triangleUnits G := ⟨t_start_set, ht_start_mem⟩
  let N : ℕ := Fintype.card (triangleUnits G)
  have hpath_lt : ∀ {v : triangleUnits G} (p : M.Walk t_start v), p.IsPath → p.length < N := by
    intro v p hp
    have hlen := hp.support_nodup.length_le_card
    rw [Graph.Walk.length_support] at hlen
    exact Nat.lt_of_succ_le hlen
  let S_len : Finset ℕ := Finset.range N |>.filter fun n ↦
    ∃ (v : triangleUnits G) (p : M.Walk t_start v), p.IsPath ∧ p.length = n
  have h0_mem : 0 ∈ S_len := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by
      have hlen0 := hpath_lt (Graph.Walk.nil : M.Walk t_start t_start)
        ((Graph.Walk.isPath_def _).mpr (by simp))
      rwa [Graph.Walk.length_nil] at hlen0),
    ⟨t_start, Graph.Walk.nil, (Graph.Walk.isPath_def _).mpr (by simp),
      Graph.Walk.length_nil⟩⟩
  let m := S_len.max' ⟨0, h0_mem⟩
  obtain ⟨t_a, p, hp_path, hp_len⟩ := (Finset.mem_filter.mp (S_len.max'_mem ⟨0, h0_mem⟩)).2
  have hp_max : ∀ (v : triangleUnits G) (q : M.Walk t_start v), q.IsPath → q.length ≤ p.length := by
    intro v q hq
    rw [hp_len]
    exact Finset.le_max' S_len q.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hpath_lt q hq), ⟨v, q, hq, rfl⟩⟩)
  obtain ⟨v_start, hv_start⟩ := Finset.card_pos.mp
    (by rw [((mem_triangleUnits_iff G t_start.1).mp t_start.2).card_eq]; omega)
  let u_start : TriangleVert G := ⟨v_start, t_start.1, t_start.2, hv_start⟩
  have hex_avoid : ∃ e₁ : Sym2 (TriangleVert G),
      ∀ e ∈ p.edges, e ∈ M.incidenceSet t_a → e = e₁ := by
    cases hrev : p.reverse with
    | nil =>
      refine ⟨s(u_start, u_start), fun e he _ ↦ ?_⟩
      have hlen : p.edges = [] := by
        have := congrArg Graph.Walk.edges hrev
        simp only [Graph.Walk.edges_reverse, Graph.Walk.edges_nil,
          List.reverse_eq_nil_iff] at this
        exact this
      rw [hlen] at he
      cases he
    | @cons _ t_prev _ e₁ h₁ q =>
      have hrev_path : (Graph.Walk.cons e₁ h₁ q).IsPath := by
        rw [← hrev]; exact (Graph.Walk.isPath_reverse p).mpr hp_path
      have hta_not : t_a ∉ q.support := ((Graph.Walk.isPath_cons e₁ h₁ q).mp hrev_path).2
      refine ⟨e₁, fun e he hinc ↦ ?_⟩
      have he_rev : e ∈ (Graph.Walk.cons e₁ h₁ q).edges := by
        rw [← hrev, Graph.Walk.edges_reverse, List.mem_reverse]; exact he
      rw [Graph.Walk.edges_cons, List.mem_cons] at he_rev
      rcases he_rev with rfl | he_q
      · rfl
      · exfalso
        obtain ⟨w, hw⟩ := hinc
        exact hta_not (q.mem_support_of_isLink_of_mem_edges hw he_q)
  obtain ⟨e₁, he₁⟩ := hex_avoid
  have hcard3 : (M.incidenceSet t_a).encard = 3 :=
    (Graph.isRegularOfDegree_def.mp hreg) t_a (Set.mem_univ _)
  have hne_diff : (M.incidenceSet t_a \ {e₁}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    have hle := Set.encard_le_encard h_empty
    rw [hcard3, Set.encard_singleton] at hle
    exact absurd hle (by decide)
  obtain ⟨e₀, he₀_inc, he₀_ne1⟩ := hne_diff
  have he₀_not_p : e₀ ∉ p.edges := fun hm ↦ he₀_ne1 (he₁ e₀ hm he₀_inc)
  obtain ⟨t_b, h₀_link⟩ := he₀_inc
  have htb_mem : t_b ∈ p.support := by
    by_contra htb_not
    let q := (Graph.Walk.cons e₀ h₀_link.symm p.reverse).reverse
    have hq_path : q.IsPath := by
      rw [Graph.Walk.isPath_reverse, Graph.Walk.isPath_cons]
      refine ⟨(Graph.Walk.isPath_reverse p).mpr hp_path, fun hm ↦ htb_not ?_⟩
      rwa [Graph.Walk.support_reverse, List.mem_reverse] at hm
    have hq_len : q.length = p.length + 1 := by
      dsimp only [q]
      rw [Graph.Walk.length_reverse, Graph.Walk.length_cons, Graph.Walk.length_reverse]
    have hle := hp_max t_b q hq_path
    omega
  obtain ⟨r, hr_edges⟩ := exists_walk_of_mem_support p htb_mem
  have hr_del_ne : Nonempty ((M.deleteEdges {e₀}).Walk t_b t_a) :=
    walk_deleteEdges r (fun e he heq ↦ he₀_not_p (heq ▸ hr_edges e he))
  obtain ⟨r_del⟩ := hr_del_ne
  have hdel_ba : (M.deleteEdges {e₀}).Reachable t_b t_a :=
    r_del.reachable (by rw [Graph.vertexSet_deleteEdges]; exact Set.mem_univ _)
  have hdel_ab : (M.deleteEdges {e₀}).Reachable t_a t_b := hdel_ba.symm
  have ⟨u, he₀_eq, hu_ends⟩ := h₀_link
  have hne_ends : triOf hconn hclaw hcubic hnk4 u ≠
      triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) :=
    triOf_ne_triOf_chainPartner hconn hclaw hcubic hnk4 hno_br u
  refine ⟨u, hne_ends, fun x y ↦ ?_⟩
  rw [← he₀_eq]
  obtain ⟨w_xy⟩ :=
    (Graph.reachable_def.mp (contractionMultigraph_reachable hconn hclaw hcubic hnk4 x y)).2
  induction w_xy with
  | nil => exact Graph.Reachable.refl (by rw [Graph.vertexSet_deleteEdges]; exact Set.mem_univ _)
  | @cons a b c e h _ ih =>
    have hab_del : (M.deleteEdges {e₀}).Reachable a b := by
      by_cases he0 : e = e₀
      · have h' : M.IsLink e₀ a b := he0 ▸ h
        rcases Graph.IsLink.eq_and_eq_or_eq_and_eq h₀_link h' with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdel_ab
        · exact hdel_ba
      · exact Graph.IsLink.reachable
          ((M.deleteEdges_isLink _ _ _ _).mpr ⟨h, he0⟩)
    exact hab_del.trans ih

end ContractionConnectivity

section NoBraceletCase

variable {V : Type*}

private lemma triangle_forcing_of_two_and_ext [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {S : Set V} {t : Finset V}
    (ht : IsTriangleUnit G t) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v)
    (hu_cl : u ∈ G.zeroForcingClosure S) (hv_cl : v ∈ G.zeroForcingClosure S)
    (hext_cl : triVertExt G hcubic ht hu ∈ G.zeroForcingClosure S) :
    (t : Set V) ⊆ G.zeroForcingClosure S := by
  classical
  have hsub_uv : ({u, v} : Finset V) ⊆ t := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hcard1 : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_uv, ht.card_eq, Finset.card_pair huv]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
  have hw_mem : w ∈ t \ {u, v} := by rw [hw_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
  have ht_eq : t = {u, v, w} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · by_cases hqu : q = u
      · exact Or.inl hqu
      · by_cases hqv : q = v
        · exact Or.inr (Or.inl hqv)
        · have hqs : q ∈ t \ {u, v} :=
            Finset.mem_sdiff.mpr ⟨hq, by simp [hqu, hqv]⟩
          rw [hw_eq, Finset.mem_singleton] at hqs
          exact Or.inr (Or.inr hqs)
    · rcases hq with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hw_mem.1
  have hw_cl : w ∈ G.zeroForcingClosure S := by
    refine mem_zeroForcingClosure_of_neighbors hu_cl
      (ht.1.isClique hu hw_mem.1 (Ne.symm hw_mem.2.1)) fun z hzu hzw ↦ ?_
    by_cases hz_t : z ∈ t
    · rw [ht_eq] at hz_t
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_t
      rcases hz_t with rfl | rfl | rfl
      · exact absurd hzu (G.loopless.irrefl _)
      · exact hv_cl
      · exact absurd rfl hzw
    · rw [triVertExt_unique hcubic ht hu hz_t hzu]
      exact hext_cl
  intro q hq
  rw [Finset.mem_coe, ht_eq] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

private lemma grow_forcing_triangles [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (u₀ : TriangleVert G)
    (hdel_conn : ∀ x y : triangleUnits G,
      ((contractionMultigraph hconn hclaw hcubic hnk4).deleteEdges
        {s(u₀, chainPartner hconn hclaw hcubic hnk4 u₀)}).Reachable x y)
    (hubOf : Finset V → V)
    (hhubOf_mem : ∀ d ∈ diamondUnits G, hubOf d ∈ diamondHubs G d)
    (S₀ : Finset V)
    (hS₀_hubs : ∀ d ∈ diamondUnits G, hubOf d ∈ S₀) :
    let v₀ := chainPartner hconn hclaw hcubic hnk4 u₀
    let t_a := triOf hconn hclaw hcubic hnk4 u₀
    let t_b := triOf hconn hclaw hcubic hnk4 v₀
    ∀ (n : ℕ) (W : Finset (triangleUnits G)) (S : Finset V),
      t_a ∈ W → S₀ ⊆ S → (∀ t ∈ W, (t.1 : Set V) ⊆ G.zeroForcingClosure (S : Set V)) →
      S.card ≤ 3 + diamondUnitCount G + (W \ {t_a, t_b}).card →
      (Finset.univ : Finset (triangleUnits G)).card - W.card ≤ n →
      ∃ S_final : Finset V,
        S₀ ⊆ S_final ∧
        (∀ t : triangleUnits G, (t.1 : Set V) ⊆ G.zeroForcingClosure (S_final : Set V)) ∧
        S_final.card ≤ 3 + diamondUnitCount G +
          ((Finset.univ : Finset (triangleUnits G)) \ {t_a, t_b}).card := by
  intro v₀ t_a t_b n
  let M := contractionMultigraph hconn hclaw hcubic hnk4
  let e₀ := s(u₀, v₀)
  have h_all_hubs : ∀ (S : Finset V), S₀ ⊆ S →
      ∀ (u : TriangleVert G), ∀ d ∈ chainDiamonds hconn hclaw hcubic hnk4 u,
        ∃ h ∈ diamondHubs G d, h ∈ (S : Set V) := by
    intro S hS u d hd
    have hd_unit : d ∈ diamondUnits G :=
      (mem_diamondUnits_iff G d).mpr (mem_chainDiamonds_isDiamondUnit hconn hclaw hcubic hnk4 u hd)
    exact ⟨hubOf d, hhubOf_mem d hd_unit, Finset.mem_coe.mpr (hS (hS₀_hubs d hd_unit))⟩
  induction n with
  | zero =>
    intro W S _ hS₀_S hW_cl hS_card hdiff
    have hW_univ : W = Finset.univ :=
      Finset.eq_univ_of_forall fun t ↦ by
        by_contra ht
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ W, fun heq ↦ ht (heq ▸ Finset.mem_univ t)⟩)
        omega
    exact ⟨S, hS₀_S, fun t ↦ hW_cl t (hW_univ ▸ Finset.mem_univ t), hW_univ ▸ hS_card⟩
  | succ n ih =>
    intro W S hta_W hS₀_S hW_cl hS_card hdiff
    by_cases hW_univ : W = Finset.univ
    · exact ⟨S, hS₀_S, fun t ↦ hW_cl t (hW_univ ▸ Finset.mem_univ t), hW_univ ▸ hS_card⟩
    · have hex_out : ∃ t_out : triangleUnits G, t_out ∉ W := by
        by_contra hnone; push Not at hnone
        exact hW_univ (Finset.eq_univ_of_forall hnone)
      obtain ⟨t_out, htout_W⟩ := hex_out
      obtain ⟨q_walk⟩ := (Graph.reachable_def.mp (hdel_conn t_a t_out)).2
      have hex_cross : ∃ t₁ ∈ W, ∃ t₂ ∉ W, ∃ e : Sym2 (TriangleVert G),
          (M.deleteEdges {e₀}).IsLink e t₁ t₂ := by
        suffices haux : ∀ {a b : triangleUnits G} (w : (M.deleteEdges {e₀}).Walk a b),
            a ∈ W → b ∉ W → ∃ t₁ ∈ W, ∃ t₂ ∉ W, ∃ e,
              (M.deleteEdges {e₀}).IsLink e t₁ t₂ from
          haux q_walk hta_W htout_W
        intro a b w ha hb
        induction w with
        | nil => exact absurd ha hb
        | @cons a b c e h _ ih_w =>
          by_cases hb_W : b ∈ W
          · exact ih_w hb_W hb
          · exact ⟨a, ha, b, hb_W, e, h⟩
      obtain ⟨t₁, ht₁_W, t₂, ht₂_W, e, hlink_del⟩ := hex_cross
      have hlink_M : M.IsLink e t₁ t₂ := ((M.deleteEdges_isLink _ _ _ _).mp hlink_del).1
      have he_ne0 : e ≠ e₀ := ((M.deleteEdges_isLink _ _ _ _).mp hlink_del).2
      obtain ⟨u_raw, he_eq, hu_ends⟩ := hlink_M
      have hex_dir : ∃ x : TriangleVert G, e = s(x, chainPartner hconn hclaw hcubic hnk4 x) ∧
          triOf hconn hclaw hcubic hnk4 x = t₁ ∧
          triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 x) = t₂ := by
        rcases hu_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨u_raw, he_eq, h1, h2⟩
        · exact ⟨chainPartner hconn hclaw hcubic hnk4 u_raw,
            he_eq.trans (by rw [chainPartner_involutive, Sym2.eq_swap]),
            h2, by rw [chainPartner_involutive]; exact h1⟩
      obtain ⟨x, he_x, hx_t1, hy_t2⟩ := hex_dir
      let y := chainPartner hconn hclaw hcubic hnk4 x
      have hx_forcing := chain_forcing_step hconn hclaw hcubic hnk4 x
        (by rw [hx_t1]; exact hW_cl t₁ ht₁_W) (h_all_hubs S hS₀_S x)
      have hy_cl : y.1 ∈ G.zeroForcingClosure (S : Set V) := hx_forcing.2.1
      have hy_ext_cl : triVertExt G hcubic
          ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2)
          (mem_triOf hconn hclaw hcubic hnk4 y) ∈ G.zeroForcingClosure (S : Set V) :=
        hx_forcing.2.2
      by_cases ht2_b : t₂ = t_b
      · have hy_ne_v0 : y ≠ v₀ := by
          intro hy_v0
          apply he_ne0
          have hx_u0 : x = u₀ := by
            have := congrArg (chainPartner hconn hclaw hcubic hnk4) hy_v0
            simpa [y, v₀, chainPartner_involutive] using this
          rw [he_x, hx_u0]
        have hv0_forcing := chain_forcing_step hconn hclaw hcubic hnk4 u₀
          (hW_cl t_a hta_W) (h_all_hubs S hS₀_S u₀)
        have hv0_cl : v₀.1 ∈ G.zeroForcingClosure (S : Set V) := hv0_forcing.2.1
        have hv0_ext_cl : triVertExt G hcubic
            ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v₀).2)
            (mem_triOf hconn hclaw hcubic hnk4 v₀) ∈ G.zeroForcingClosure (S : Set V) :=
          hv0_forcing.2.2
        have hy_mem_tb : y.1 ∈ t_b.1 := by
          rw [← ht2_b, ← hy_t2]; exact mem_triOf hconn hclaw hcubic hnk4 y
        have ht_b_cl : (t_b.1 : Set V) ⊆ G.zeroForcingClosure (S : Set V) :=
          triangle_forcing_of_two_and_ext hcubic
            ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v₀).2)
            (mem_triOf hconn hclaw hcubic hnk4 v₀) hy_mem_tb
            (Subtype.coe_ne_coe.mpr hy_ne_v0.symm) hv0_cl hy_cl hv0_ext_cl
        have hcard_W' : (insert t₂ W \ {t_a, t_b}).card = (W \ {t_a, t_b}).card := by
          rw [ht2_b]
          congr 1
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hcard_ins : (insert t₂ W).card = W.card + 1 := Finset.card_insert_of_notMem ht₂_W
        have hW_le : W.card < (Finset.univ : Finset (triangleUnits G)).card := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ W, hW_univ⟩)
          simpa using this
        refine ih (insert t₂ W) S (Finset.mem_insert_of_mem hta_W) hS₀_S (fun t ht ↦ ?_)
          (hcard_W' ▸ hS_card) (by omega)
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | ht_W
        · rw [ht2_b]; exact ht_b_cl
        · exact hW_cl t ht_W
      · have hy_mem_t2 : y.1 ∈ t₂.1 := by rw [← hy_t2]; exact mem_triOf hconn hclaw hcubic hnk4 y
        have herase_pos : 0 < (t₂.1.erase y.1).card := by
          rw [Finset.card_erase_of_mem hy_mem_t2,
            ((mem_triangleUnits_iff G t₂.1).mp t₂.2).card_eq]
          omega
        obtain ⟨z, hz_erase⟩ := Finset.card_pos.mp herase_pos
        obtain ⟨hzy, hz_mem⟩ := Finset.mem_erase.mp hz_erase
        have hmono : G.zeroForcingClosure (S : Set V) ⊆
            G.zeroForcingClosure ((insert z S : Finset V) : Set V) :=
          G.zeroForcingClosure_mono (Finset.coe_subset.mpr (Finset.subset_insert z S))
        have hz_cl : z ∈ G.zeroForcingClosure ((insert z S : Finset V) : Set V) :=
          G.subset_zeroForcingClosure _ (Finset.mem_coe.mpr (Finset.mem_insert_self z S))
        have hty := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2
        have hy_mem_tri : y.1 ∈ (triOf hconn hclaw hcubic hnk4 y).1 :=
          mem_triOf hconn hclaw hcubic hnk4 y
        have hz_mem_tri : z ∈ (triOf hconn hclaw hcubic hnk4 y).1 := by
          rw [hy_t2]; exact hz_mem
        have ht2_cl : (t₂.1 : Set V) ⊆ G.zeroForcingClosure ((insert z S : Finset V) : Set V) := by
          rw [← hy_t2]
          exact triangle_forcing_of_two_and_ext hcubic hty hy_mem_tri hz_mem_tri hzy.symm
            (hmono hy_cl) hz_cl (hmono hy_ext_cl)
        have hdiff_sub : insert t₂ W \ {t_a, t_b} = insert t₂ (W \ {t_a, t_b}) := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun ⟨h1, h2a, h2b⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2a, h2b⟩),
            fun h ↦ h.elim (fun hq ↦ ⟨Or.inl hq, fun h ↦ ht₂_W (hq ▸ h ▸ hta_W),
              fun h ↦ ht2_b (hq ▸ h)⟩) (fun ⟨h1, h2a, h2b⟩ ↦ ⟨Or.inr h1, h2a, h2b⟩)⟩
        have hnot_in_diff : t₂ ∉ W \ {t_a, t_b} := fun hm ↦ ht₂_W (Finset.mem_sdiff.mp hm).1
        have hcard_W' : (insert t₂ W \ {t_a, t_b}).card = (W \ {t_a, t_b}).card + 1 := by
          rw [hdiff_sub, Finset.card_insert_of_notMem hnot_in_diff]
        have hS'_card : (insert z S).card ≤
            3 + diamondUnitCount G + (insert t₂ W \ {t_a, t_b}).card := by
          rw [hcard_W']
          exact (Finset.card_insert_le z S).trans (by omega)
        have hcard_ins : (insert t₂ W).card = W.card + 1 := Finset.card_insert_of_notMem ht₂_W
        have hW_le : W.card < (Finset.univ : Finset (triangleUnits G)).card := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ W, hW_univ⟩)
          simpa using this
        refine ih (insert t₂ W) (insert z S) (Finset.mem_insert_of_mem hta_W)
          (hS₀_S.trans (Finset.subset_insert z S)) (fun t ht ↦ ?_) hS'_card (by omega)
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | ht_W
        · exact ht2_cl
        · exact (hW_cl t ht_W).trans hmono

/-- **Case 3, Subcase I (no diamond bracelet, lines 601–656)**: for every finite connected
claw-free cubic graph `G ≇ K₄` with $T > 0$ triangle units and no diamond bracelet,
$$Z(G) \le T + D + 1.$$ -/
theorem
    zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_not_hasDiamondBracelet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : 0 < triangleUnitCount G) (hno_br : ¬ HasDiamondBracelet G) :
    G.zeroForcingNumber ≤ triangleUnitCount G + diamondUnitCount G + 1 := by
  classical
  have hT_ge2 : 2 ≤ triangleUnitCount G := by
    obtain ⟨k, hk⟩ := even_triangleUnitCount hconn hclaw hcubic hnk4
    omega
  obtain ⟨u₀, hta_ne_tb, hdel_conn⟩ :=
    exists_nonbridge_edge_contractionMultigraph hconn hclaw hcubic hnk4 hT hno_br
  let v₀ := chainPartner hconn hclaw hcubic hnk4 u₀
  let t_a := triOf hconn hclaw hcubic hnk4 u₀
  let t_b := triOf hconn hclaw hcubic hnk4 v₀
  have hex_hub : ∀ d : Finset V, ∃ h : V, d ∈ diamondUnits G → h ∈ diamondHubs G d := by
    intro d
    by_cases hd : d ∈ diamondUnits G
    · obtain ⟨_, _, c, _, _, _, _, _, _, _, _, _, hhubs, _⟩ :=
        diamondUnit_tips_and_hubs hcubic ((mem_diamondUnits_iff G d).mp hd)
      exact ⟨c, fun _ ↦ by rw [hhubs]; simp⟩
    · exact ⟨u₀.1, fun h ↦ absurd h hd⟩
  let hubOf : Finset V → V := fun d ↦ Classical.choose (hex_hub d)
  have hhubOf_mem : ∀ d ∈ diamondUnits G, hubOf d ∈ diamondHubs G d :=
    fun d hd ↦ Classical.choose_spec (hex_hub d) hd
  let S_hubs : Finset V := (diamondUnits G).image hubOf
  let S₀ : Finset V := t_a.1 ∪ S_hubs
  have hS₀_card : S₀.card ≤ 3 + diamondUnitCount G := by
    calc S₀.card
        ≤ t_a.1.card + S_hubs.card := Finset.card_union_le _ _
      _ ≤ 3 + (diamondUnits G).card := by
          rw [((mem_triangleUnits_iff G t_a.1).mp t_a.2).card_eq]
          exact Nat.add_le_add_left Finset.card_image_le 3
      _ = 3 + diamondUnitCount G := by rw [diamondUnitCount_def]
  have hS₀_hubs : ∀ d ∈ diamondUnits G, hubOf d ∈ S₀ := fun d hd ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem hubOf hd)
  have hW₀_cl : ∀ t ∈ ({t_a} : Finset (triangleUnits G)),
      (t.1 : Set V) ⊆ G.zeroForcingClosure (S₀ : Set V) := by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact Set.Subset.trans (Finset.coe_subset.mpr Finset.subset_union_left)
      (G.subset_zeroForcingClosure (S₀ : Set V))
  have hemp : ({t_a} : Finset (triangleUnits G)) \ {t_a, t_b} = ∅ := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, iff_false, not_and, not_not]
    rintro rfl
    exact Or.inl rfl
  obtain ⟨S_final, hS₀_Sf, hSf_tris, hSf_card⟩ :=
    grow_forcing_triangles hconn hclaw hcubic hnk4 u₀ hdel_conn hubOf hhubOf_mem S₀ hS₀_hubs
      ((Finset.univ : Finset (triangleUnits G)).card - ({t_a} : Finset (triangleUnits G)).card)
      {t_a} S₀ (Finset.mem_singleton_self t_a) Finset.Subset.rfl hW₀_cl
      (by rw [hemp, Finset.card_empty, add_zero]; exact hS₀_card) le_rfl
  have hSf_zf : G.IsZeroForcingSet (S_final : Set V) := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    intro v
    have hv_all : v ∈ (triangleUnits G).biUnion id ∪ (diamondUnits G).biUnion id := by
      rw [biUnion_units_eq_univ hconn hclaw hcubic hnk4]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv_all with ht | hd
    · obtain ⟨t, ht_mem, hvt⟩ := Finset.mem_biUnion.mp ht
      exact hSf_tris ⟨t, ht_mem⟩ hvt
    · obtain ⟨d, hd_mem, hvd⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨t₁, t₂, L, hchain, hd_L⟩ :=
        exists_bracelet_or_maximalChain_of_mem_diamondUnits hconn hclaw hcubic hnk4 hT hd_mem
      obtain ⟨_, _, _, _, u, _, _, rfl⟩ := hchain
      have h_hubs_f : ∀ d' ∈ chainDiamonds hconn hclaw hcubic hnk4 u,
          ∃ h ∈ diamondHubs G d', h ∈ (S_final : Set V) := by
        intro d' hd'
        have hd'_unit : d' ∈ diamondUnits G :=
          (mem_diamondUnits_iff G d').mpr
            (mem_chainDiamonds_isDiamondUnit hconn hclaw hcubic hnk4 u hd')
        exact ⟨hubOf d', hhubOf_mem d' hd'_unit, Finset.mem_coe.mpr (hS₀_Sf (hS₀_hubs d' hd'_unit))⟩
      have hc := chain_forcing_step hconn hclaw hcubic hnk4 u
        (hSf_tris (triOf hconn hclaw hcubic hnk4 u)) h_hubs_f
      exact hc.1 d hd_L hvd
  have hdiff_card : ((Finset.univ : Finset (triangleUnits G)) \ {t_a, t_b}).card =
      triangleUnitCount G - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
      triangleUnitCount_def, Finset.card_pair hta_ne_tb]
  change S_final.card ≤ 3 + diamondUnitCount G +
      ((Finset.univ : Finset (triangleUnits G)) \ {t_a, t_b}).card at hSf_card
  rw [hdiff_card] at hSf_card
  calc G.zeroForcingNumber
      ≤ (S_final : Set V).ncard := G.zeroForcingNumber_le_of_isZeroForcingSet hSf_zf
    _ = S_final.card := Set.ncard_coe_finset S_final
    _ ≤ triangleUnitCount G + diamondUnitCount G + 1 := by omega

/-- **Case 3, Subcase I (lines 601–656)**: if a finite connected claw-free cubic graph `G ≇ K₄`
has $T > 0$ triangle units, $D > 0$ diamond units, and no diamond bracelet, then
$Z(G) \le \alpha(G)$. -/
theorem zeroForcingNumber_le_indepNum_of_pos_of_not_hasDiamondBracelet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : 0 < triangleUnitCount G) (hD : 0 < diamondUnitCount G)
    (hno_br : ¬ HasDiamondBracelet G) :
    G.zeroForcingNumber ≤ G.indepNum :=
  (zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_not_hasDiamondBracelet
    hconn hclaw hcubic hnk4 hT hno_br).trans
    (triangleUnitCount_add_diamondUnitCount_add_one_le_indepNum hconn hclaw hcubic hnk4 hD)

end NoBraceletCase

section UnconditionalFacts

/-- The complete graph $K_4$ has zero forcing number `3`. -/
theorem top_fin4_zeroForcingNumber : (⊤ : SimpleGraph (Fin 4)).zeroForcingNumber = 3 := by
  simpa using SimpleGraph.zeroForcingNumber_top (V := Fin 4)

/-- The complete graph $K_4$ has independence number `1`. -/
theorem top_fin4_indepNum : (⊤ : SimpleGraph (Fin 4)).indepNum = 1 :=
  SimpleGraph.indepNum_top_of_nonempty

/-- **Proposition 2.1 (all connected claw-free cubic graphs)**: every finite connected claw-free
cubic graph (including $K_4$, where $T = 4$) has an even number $T$ of triangle units. -/
theorem even_triangleUnitCount_all {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3) :
    Even (triangleUnitCount G) := by
  classical
  by_cases hk4 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G)
  · obtain ⟨e⟩ := hk4
    rw [← triangleUnitCount_eq_of_iso e]
    have hnot_diam : ∀ d : Finset (Fin 4), ¬ IsDiamondUnit (⊤ : SimpleGraph (Fin 4)) d := by
      rintro d ⟨f⟩
      have hne : (f 0).1 ≠ (f 3).1 := fun h ↦ by cases f.injective (Subtype.ext h)
      have hadj : ((⊤ : SimpleGraph (Fin 4)).induce (d : Set (Fin 4))).Adj (f 0) (f 3) := hne
      have hd_adj : SimpleGraph.diamondGraph.Adj 0 3 := f.map_adj_iff.mp hadj
      exact absurd hd_adj (by decide)
    have htri_eq : triangleUnits (⊤ : SimpleGraph (Fin 4)) = Finset.powersetCard 3 Finset.univ := by
      ext s
      rw [mem_triangleUnits_iff, isTriangleUnit_iff, Finset.mem_powersetCard]
      refine ⟨fun ⟨hs, _⟩ ↦ ⟨Finset.subset_univ s, hs.card_eq⟩, fun ⟨_, hcard⟩ ↦ ⟨⟨?_, hcard⟩, ?_⟩⟩
      · intro x _ y _ hxy; exact hxy
      · intro d hd _; exact hnot_diam d hd
    rw [triangleUnitCount_def, htri_eq, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    exact ⟨2, rfl⟩
  · exact even_triangleUnitCount hconn hclaw hcubic (not_nonempty_iff.mp hk4)

/-- **Lemma 1.3 (`\label{Ncubic}`, order-$n$ form for $Z$)**: for every $m \ge 2$,
$Z(N_m) = |V(N_m)| / 4 + 2$. -/
theorem diamondNecklace_zeroForcingNumber_card {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklace m).zeroForcingNumber = Fintype.card (Fin m × Fin 4) / 4 + 2 := by
  rw [diamondNecklace_zeroForcingNumber hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **Lemma 1.3 (`\label{Ncubic}`, order-$n$ form for $\alpha$)**: for every $m \ge 2$,
$\alpha(N_m) = \lfloor \frac{3}{8} |V(N_m)| \rfloor$. -/
theorem diamondNecklace_indepNum_card {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklace m).indepNum = 3 * Fintype.card (Fin m × Fin 4) / 8 := by
  rw [diamondNecklace_indepNum hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

end UnconditionalFacts

end Papers.arxiv_2607_12890
