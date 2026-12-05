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

public import Papers.arxiv_2607_12890.DiamondFree
public import Papers.arxiv_2607_12890.DiamondNecklace

/-!
# Section 2.1 (Question 1): Characterization of $Z(G) = \alpha(G) + 1$ (`arXiv:2607.12890v1`)

Formalization of Section 2.1 (`\label{eq:z=alpha+1}`, lines 348–656) of Jorge Lozano,
Shahla Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*: for every finite
connected claw-free cubic graph $G \not\cong K_4$,
$$Z(G) \le \alpha(G) + 1,$$
with equality $Z(G) = \alpha(G) + 1$ if and only if $G$ is isomorphic to $C_3 \Box K_2$,
$N_2$, or $N_3$, and $Z(G) \le \alpha(G)$ for all other graphs in the family.

## Main declarations

- **Case 1 ($T = 0$, diamond necklaces)**:
  `zeroForcingNumber_le_indepNum_add_one_of_triangleUnitCount_eq_zero`,
  `zeroForcingNumber_le_indepNum_of_triangleUnitCount_eq_zero_of_ne_necklaces`.
- **Case 2 ($D = 0$, diamond-free graphs)**:
  `zeroForcingNumber_eq_indepNum_add_one_of_iso_prismC3K2`,
  `zeroForcingNumber_le_indepNum_of_isDiamondFree_of_ne_prismC3K2`.
- **Brooks independence lower bound ($D > 0$)**:
  `triangleUnitCount_add_diamondUnitCount_add_one_le_indepNum`.
- **Case 3, Subcase II (bracelet present)**:
  `zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_hasDiamondBracelet`,
  `zeroForcingNumber_le_indepNum_of_hasDiamondBracelet`.

## Source correspondence

Corresponds to Section 2.1 (lines 348–656) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Case 1 ($T = 0$, lines 450–454):
  `zeroForcingNumber_le_indepNum_add_one_of_triangleUnitCount_eq_zero`.
- Case 2 ($D = 0$, lines 456–583): `zeroForcingNumber_eq_indepNum_add_one_of_iso_prismC3K2`,
  `zeroForcingNumber_le_indepNum_of_isDiamondFree_of_ne_prismC3K2`.
- Case 3, Subcase II (diamond bracelet, lines 591–600):
  `zeroForcingNumber_le_indepNum_of_hasDiamondBracelet`.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

/-! ### 1. Case 1: Triangle-Free Graphs ($T = 0$, Diamond Necklaces $N_D$) -/

section TriangleFreeCase

variable {V : Type*} {G : SimpleGraph V}

/-- A finite triangle-free graph (`G.CliqueFree 3`) has zero triangle units. -/
theorem triangleUnitCount_eq_zero_of_cliqueFree_three [Fintype V] (hcf : G.CliqueFree 3) :
    triangleUnitCount G = 0 := by
  classical
  rw [triangleUnitCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  exact hcf t ((mem_triangleUnits_iff G t).mp ht).1

/-- When $T = 0$ and $D \in \{2, 3\}$ ($G \cong N_2$ or $N_3$), $Z(G) = \alpha(G) + 1$. -/
theorem zeroForcingNumber_eq_indepNum_add_one_of_triangleUnitCount_eq_zero_of_mem_two_three
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : triangleUnitCount G = 0)
    (hD : diamondUnitCount G = 2 ∨ diamondUnitCount G = 3) :
    G.zeroForcingNumber = G.indepNum + 1 := by
  obtain ⟨hm2, ⟨e⟩⟩ :=
    exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero hconn hclaw hcubic hnk4 hT
  rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
    diamondNecklace_zeroForcingNumber hm2, diamondNecklace_indepNum hm2]
  omega

/-- When $T = 0$ and $D \in \{4, 5\}$ ($G \cong N_4$ or $N_5$), $Z(G) = \alpha(G)$. -/
theorem zeroForcingNumber_eq_indepNum_of_triangleUnitCount_eq_zero_of_mem_four_five
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : triangleUnitCount G = 0)
    (hD : diamondUnitCount G = 4 ∨ diamondUnitCount G = 5) :
    G.zeroForcingNumber = G.indepNum := by
  obtain ⟨hm2, ⟨e⟩⟩ :=
    exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero hconn hclaw hcubic hnk4 hT
  rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
    diamondNecklace_zeroForcingNumber hm2, diamondNecklace_indepNum hm2]
  omega

/-- When $T = 0$ and $D \ge 6$ ($G \cong N_D$ with $n \ge 24$), $Z(G) < \alpha(G)$. -/
theorem zeroForcingNumber_lt_indepNum_of_triangleUnitCount_eq_zero_of_six_le
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : triangleUnitCount G = 0) (hD : 6 ≤ diamondUnitCount G) :
    G.zeroForcingNumber < G.indepNum := by
  obtain ⟨hm2, ⟨e⟩⟩ :=
    exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero hconn hclaw hcubic hnk4 hT
  rw [e.zeroForcingNumber_eq, indepNum_eq_of_iso e,
    diamondNecklace_zeroForcingNumber hm2, diamondNecklace_indepNum hm2]
  omega

/-- **Case 1 ($T = 0$, lines 450–454)**: for every finite connected claw-free cubic graph
`G ≇ K₄` with $T = 0$ triangle units, $Z(G) \le \alpha(G) + 1$, and $Z(G) \le \alpha(G)$
whenever $G \not\cong N_2, N_3$. -/
theorem zeroForcingNumber_le_indepNum_add_one_of_triangleUnitCount_eq_zero
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : triangleUnitCount G = 0) :
    G.zeroForcingNumber ≤ G.indepNum + 1 ∧
      (IsEmpty (G ≃g diamondNecklace 2) → IsEmpty (G ≃g diamondNecklace 3) →
        G.zeroForcingNumber ≤ G.indepNum) := by
  obtain ⟨hm2, ⟨e⟩⟩ :=
    exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero hconn hclaw hcubic hnk4 hT
  have hzf : G.zeroForcingNumber = diamondUnitCount G + 2 := by
    rw [e.zeroForcingNumber_eq, diamondNecklace_zeroForcingNumber hm2]
  have hal : G.indepNum = 3 * diamondUnitCount G / 2 := by
    rw [indepNum_eq_of_iso e, diamondNecklace_indepNum hm2]
  refine ⟨by omega, fun hn2 hn3 ↦ ?_⟩
  have hne2 : diamondUnitCount G ≠ 2 := fun h2 ↦ hn2.false (h2 ▸ e)
  have hne3 : diamondUnitCount G ≠ 3 := fun h3 ↦ hn3.false (h3 ▸ e)
  omega

end TriangleFreeCase

/-! ### 2. Case 2: Diamond-Free Graphs ($D = 0$) -/

section DiamondFreeCase

variable {V : Type*} {G : SimpleGraph V}

/-- If $G \cong C_3 \Box K_2$, then $Z(G) = 3$ and $\alpha(G) = 2$, so $Z(G) = \alpha(G) + 1$. -/
theorem zeroForcingNumber_eq_indepNum_add_one_of_iso_prismC3K2
    (e : G ≃g prismC3K2) :
    G.zeroForcingNumber = 3 ∧ G.indepNum = 2 ∧ G.zeroForcingNumber = G.indepNum + 1 := by
  have hzf : G.zeroForcingNumber = 3 := by
    rw [e.zeroForcingNumber_eq, prismC3K2_zeroForcingNumber_eq_three]
  have hal : G.indepNum = 2 := by
    rw [indepNum_eq_of_iso e, prismC3K2_indepNum_eq_two]
  exact ⟨hzf, hal, by omega⟩

end DiamondFreeCase

/-! ### 3. Brooks' Theorem Independence Bound When $D > 0$ -/

section BrooksPositiveDiamondBound

private lemma eq_univ_of_closed_neighbors_q1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} {v : V} (hv : v ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) : S = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn v w
  revert hv
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)

private lemma neighborFinset_eq_triple_q1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {u a b c : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset u = {a, b, c} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
  · rw [card_neighborFinset_eq_degree, hcubic u, Finset.card_insert_of_notMem,
      Finset.card_pair hbc]
    simp [hab, hac]

private lemma cliqueFree_four_q1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) : G.CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨v, x, y, z, hvx, hvy, hvz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.mp hs.2
  have hcl := hs.1
  have havx : G.Adj v x := hcl (by simp) (by simp) hvx
  have havy : G.Adj v y := hcl (by simp) (by simp) hvy
  have havz : G.Adj v z := hcl (by simp) (by simp) hvz
  have haxy : G.Adj x y := hcl (by simp) (by simp) hxy
  have haxz : G.Adj x z := hcl (by simp) (by simp) hxz
  have hayz : G.Adj y z := hcl (by simp) (by simp) hyz
  have hNv := neighborFinset_eq_triple_q1 hcubic havx havy havz hxy hxz hyz
  have hNx := neighborFinset_eq_triple_q1 hcubic havx.symm haxy haxz hvy hvz hyz
  have hNy := neighborFinset_eq_triple_q1 hcubic havy.symm haxy.symm hayz hvx hvz hxz
  have hNz := neighborFinset_eq_triple_q1 hcubic havz.symm haxz.symm hayz.symm hvx hvy hxy
  let S : Finset V := {v, x, y, z}
  have hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [← mem_neighborFinset] at huw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hNv] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNx] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNy] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNz] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
  have huniv : S = Finset.univ :=
    eq_univ_of_closed_neighbors_q1 hconn (v := v) (by simp [S]) hclosed
  have hcard : Fintype.card V = 4 := by
    rw [← Finset.card_univ, ← huniv]; simp [S, hvx, hvy, hvz, hxy, hxz, hyz]
  let f : Fin 4 → V := ![v, x, y, z]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  exact hnk4.false
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro i j
        simp only [Equiv.ofBijective_apply, top_adj]
        fin_cases i <;> fin_cases j <;>
          simp [f, havx, havx.symm, havy, havy.symm, havz, havz.symm, haxy, haxy.symm,
            haxz, haxz.symm, hayz, hayz.symm] }

/-- **Brooks independence bound when $D > 0$**: for any finite connected claw-free cubic graph
`G ≇ K₄` with at least one diamond unit ($D > 0$), Brooks' $3$-coloring theorem implies
$\alpha(G) \ge \lceil (3T + 4D)/3 \rceil \ge T + D + 1$. -/
theorem triangleUnitCount_add_diamondUnitCount_add_one_le_indepNum
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hD : 0 < diamondUnitCount G) :
    triangleUnitCount G + diamondUnitCount G + 1 ≤ G.indepNum := by
  have hcard : Fintype.card V = 3 * triangleUnitCount G + 4 * diamondUnitCount G :=
    card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4
  have hcol : G.Colorable 3 :=
    colorable_of_forall_degree_le_of_cliqueFree (k := 3) le_rfl
      (fun v ↦ (hcubic.degree_eq v).le)
      (cliqueFree_four_q1 hconn hcubic hnk4)
  obtain ⟨S, hS⟩ :=
    exists_isNIndepSet_of_colorable (n := triangleUnitCount G + diamondUnitCount G + 1) hcol
      (by omega)
  exact hS.card_eq ▸ hS.isIndepSet.card_le_indepNum

end BrooksPositiveDiamondBound

/-! ### 4. Case 3, Subcase II: Graphs Containing a Diamond Bracelet -/

section MixedUnitsWithBracelet

private lemma diamondBracelet_triangle_isTriangleUnit
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {k : ℕ} (hk : 1 ≤ k)
    (f : diamondBracelet k ↪g G) :
    IsTriangleUnit G {f (.inl 0), f (.inl 1), f (.inl 2)} := by
  let a := f (.inl 0); let b := f (.inl 1); let c := f (.inl 2)
  let ik : Fin k := ⟨k - 1, by omega⟩
  let i0 : Fin k := ⟨0, hk⟩
  let ak := f (.inr (ik, 0)); let b0 := f (.inr (i0, 1))
  have hab : a ≠ b := f.injective.ne (by simp)
  have hac : a ≠ c := f.injective.ne (by simp)
  have hbc : b ≠ c := f.injective.ne (by simp)
  have hadj_ab : G.Adj a b := f.map_adj_iff.mpr (by simp)
  have hadj_ac : G.Adj a c := f.map_adj_iff.mpr (by simp)
  have hadj_bc : G.Adj b c := f.map_adj_iff.mpr (by simp)
  have hadj_a_ak : G.Adj a ak :=
    f.map_adj_iff.mpr (by simp [ik]; omega)
  have hadj_b_b0 : G.Adj b b0 :=
    f.map_adj_iff.mpr (by simp [i0])
  have hNa : G.neighborFinset a = {b, c, ak} :=
    neighborFinset_eq_triple_q1 hcubic hadj_ab hadj_ac hadj_a_ak hbc
      (f.injective.ne (by simp)) (f.injective.ne (by simp))
  have hNb : G.neighborFinset b = {a, c, b0} :=
    neighborFinset_eq_triple_q1 hcubic hadj_ab.symm hadj_bc hadj_b_b0 hac
      (f.injective.ne (by simp)) (f.injective.ne (by simp))
  refine ⟨⟨fun x hx y hy hxy ↦ ?_, ?_⟩, fun d hd hsub ↦ ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hadj_ab | exact hadj_ab.symm |
        exact hadj_ac | exact hadj_ac.symm | exact hadj_bc | exact hadj_bc.symm
  · rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
      Finset.card_pair hbc]
  · have hdiff_card : (d \ {a, b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hd.card_eq,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩),
        Finset.card_pair hbc]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
    have hw_mem : w ∈ d \ {a, b, c} := by rw [hw]; simp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      not_or] at hw_mem
    obtain ⟨e⟩ := hd
    have h4edges : ∃ u ∈ ({a, b, c} : Finset V), ∃ v ∈ ({a, b, c} : Finset V),
        u ≠ v ∧ G.Adj w u ∧ G.Adj w v := by
      obtain ⟨ja, hja⟩ : ∃ ja : Fin 4, e ja = ⟨a, hsub (by simp [a])⟩ :=
        ⟨e.symm ⟨a, hsub (by simp [a])⟩, e.apply_symm_apply _⟩
      obtain ⟨jb, hjb⟩ : ∃ jb : Fin 4, e jb = ⟨b, hsub (by simp [b])⟩ :=
        ⟨e.symm ⟨b, hsub (by simp [b])⟩, e.apply_symm_apply _⟩
      obtain ⟨jc, hjc⟩ : ∃ jc : Fin 4, e jc = ⟨c, hsub (by simp [c])⟩ :=
        ⟨e.symm ⟨c, hsub (by simp [c])⟩, e.apply_symm_apply _⟩
      obtain ⟨jw, hjw⟩ : ∃ jw : Fin 4, e jw = ⟨w, hw_mem.1⟩ :=
        ⟨e.symm ⟨w, hw_mem.1⟩, e.apply_symm_apply _⟩
      have he_ja : (e ja).1 = a := congrArg Subtype.val hja
      have he_jb : (e jb).1 = b := congrArg Subtype.val hjb
      have he_jc : (e jc).1 = c := congrArg Subtype.val hjc
      have he_jw : (e jw).1 = w := congrArg Subtype.val hjw
      have hjab : ja ≠ jb := fun h ↦ hab (by rw [← he_ja, ← he_jb, h])
      have hjac : ja ≠ jc := fun h ↦ hac (by rw [← he_ja, ← he_jc, h])
      have hjbc : jb ≠ jc := fun h ↦ hbc (by rw [← he_jb, ← he_jc, h])
      have hjwa : ja ≠ jw := fun h ↦ hw_mem.2.1 (by rw [← he_ja, ← he_jw, h])
      have hjwb : jb ≠ jw := fun h ↦ hw_mem.2.2.1 (by rw [← he_jb, ← he_jw, h])
      have hjwc : jc ≠ jw := fun h ↦ hw_mem.2.2.2 (by rw [← he_jc, ← he_jw, h])
      have htri_set : ({ja, jb, jc} : Finset (Fin 4)) = Finset.univ.erase jw := by
        refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;>
            exact Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ jw), Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [hjab, hjac]), Finset.card_pair hjbc]
      have hadj_j : ∀ p q : Fin 4, SimpleGraph.diamondGraph.Adj p q →
          G.Adj (e p).1 (e q).1 := fun p q h ↦ e.map_adj_iff.mpr h
      have hex_pair : ∃ p q : Fin 4, p ≠ q ∧
          SimpleGraph.diamondGraph.Adj jw p ∧ SimpleGraph.diamondGraph.Adj jw q := by
        fin_cases jw <;>
          first | exact ⟨1, 2, by decide, by decide, by decide⟩ |
            exact ⟨0, 3, by decide, by decide, by decide⟩
      obtain ⟨p, q, hpq, hwp, hwq⟩ := hex_pair
      have hp : p ∈ ({ja, jb, jc} : Finset (Fin 4)) := by
        rw [htri_set]
        exact Finset.mem_erase.mpr ⟨(SimpleGraph.diamondGraph.ne_of_adj hwp).symm,
          Finset.mem_univ _⟩
      have hq : q ∈ ({ja, jb, jc} : Finset (Fin 4)) := by
        rw [htri_set]
        exact Finset.mem_erase.mpr ⟨(SimpleGraph.diamondGraph.ne_of_adj hwq).symm,
          Finset.mem_univ _⟩
      have hmap : ∀ r ∈ ({ja, jb, jc} : Finset (Fin 4)), (e r).1 ∈ ({a, b, c} : Finset V) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
        rcases hr with rfl | rfl | rfl
        · exact Or.inl he_ja
        · exact Or.inr (Or.inl he_jb)
        · exact Or.inr (Or.inr he_jc)
      refine ⟨(e p).1, hmap p hp, (e q).1, hmap q hq,
        fun heq ↦ hpq (e.injective (Subtype.ext heq)),
        he_jw ▸ hadj_j jw p hwp, he_jw ▸ hadj_j jw q hwq⟩
    obtain ⟨u, hu, v, hv, huv, hwu, hwv⟩ := h4edges
    have hnot_wa_wb : ¬ (G.Adj w a ∧ G.Adj w b) := by
      rintro ⟨hwa, hwb⟩
      have h1 : w ∈ G.neighborFinset a := (mem_neighborFinset G a w).mpr hwa.symm
      have h2 : w ∈ G.neighborFinset b := (mem_neighborFinset G b w).mpr hwb.symm
      rw [hNa] at h1; rw [hNb] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · exact hw_mem.2.2.1 rfl
      · exact hw_mem.2.2.2 rfl
      · rcases h2 with h_eq | h_eq | h_eq
        · exact hw_mem.2.1 h_eq
        · exact hw_mem.2.2.2 h_eq
        · exact f.injective.ne (by simp) h_eq.symm
    have hnot_wa_wc : ¬ (G.Adj w a ∧ G.Adj w c) := by
      rintro ⟨hwa, hwc⟩
      have h1 : w ∈ G.neighborFinset a := (mem_neighborFinset G a w).mpr hwa.symm
      rw [hNa] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact hw_mem.2.2.1 rfl
      · exact hw_mem.2.2.2 rfl
      · have hbad : (diamondBracelet k).Adj (.inr (ik, 0)) (.inl 2) :=
          f.map_adj_iff.mp hwc
        simp at hbad
    have hnot_wb_wc : ¬ (G.Adj w b ∧ G.Adj w c) := by
      rintro ⟨hwb, hwc⟩
      have h2 : w ∈ G.neighborFinset b := (mem_neighborFinset G b w).mpr hwb.symm
      rw [hNb] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact hw_mem.2.1 rfl
      · exact hw_mem.2.2.2 rfl
      · have hbad : (diamondBracelet k).Adj (.inr (i0, 1)) (.inl 2) :=
          f.map_adj_iff.mp hwc
        simp at hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hnot_wa_wb ⟨hwu, hwv⟩ |
        exact hnot_wa_wb ⟨hwv, hwu⟩ | exact hnot_wa_wc ⟨hwu, hwv⟩ |
        exact hnot_wa_wc ⟨hwv, hwu⟩ | exact hnot_wb_wc ⟨hwu, hwv⟩ |
        exact hnot_wb_wc ⟨hwv, hwu⟩

private lemma diamondBracelet_diamond_isDiamondUnit
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (f : diamondBracelet k ↪g G) (i : Fin k) :
    IsDiamondUnit G
      {f (.inr (i, 0)), f (.inr (i, 1)), f (.inr (i, 2)), f (.inr (i, 3))} := by
  classical
  let d : Finset V :=
    {f (.inr (i, 0)), f (.inr (i, 1)), f (.inr (i, 2)), f (.inr (i, 3))}
  let g : Fin 4 → d
    | 0 => ⟨f (.inr (i, 0)), by simp [d]⟩
    | 1 => ⟨f (.inr (i, 2)), by simp [d]⟩
    | 2 => ⟨f (.inr (i, 3)), by simp [d]⟩
    | 3 => ⟨f (.inr (i, 1)), by simp [d]⟩
  have hinj : Function.Injective g := by
    intro p q hpq
    have hval : (g p).1 = (g q).1 := congrArg Subtype.val hpq
    fin_cases p <;> fin_cases q <;> simp only [g] at hval <;>
      first | rfl | exact absurd (f.injective hval) (by simp)
  have hcard : Fintype.card d = 4 := by
    rw [Fintype.card_coe]
    simp only [d]
    have h01 : f (.inr (i, 0)) ≠ f (.inr (i, 1)) := f.injective.ne (by simp)
    have h02 : f (.inr (i, 0)) ≠ f (.inr (i, 2)) := f.injective.ne (by simp)
    have h03 : f (.inr (i, 0)) ≠ f (.inr (i, 3)) := f.injective.ne (by simp)
    have h12 : f (.inr (i, 1)) ≠ f (.inr (i, 2)) := f.injective.ne (by simp)
    have h13 : f (.inr (i, 1)) ≠ f (.inr (i, 3)) := f.injective.ne (by simp)
    have h23 : f (.inr (i, 2)) ≠ f (.inr (i, 3)) := f.injective.ne (by simp)
    simp [h01, h02, h03, h12, h13, h23]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hbij
           map_rel_iff' := by
             intro p q
             simp only [Equiv.ofBijective_apply, induce_adj, g]
             fin_cases p <;> fin_cases q <;> simp [f.map_adj_iff] }⟩

private lemma exists_unit_forcing_step
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {U : Finset (Finset V)} {S : Set V}
    (hU_sub : U ⊆ triangleUnits G ∪ diamondUnits G)
    (hU_ne : U ≠ triangleUnits G ∪ diamondUnits G)
    (hU_ne_empty : U.Nonempty)
    (hU_cl : ∀ u ∈ U, (u : Set V) ⊆ G.zeroForcingClosure S) :
    ∃ (u_new : Finset V) (z : V),
      u_new ∈ triangleUnits G ∪ diamondUnits G ∧ u_new ∉ U ∧
      ∀ u ∈ insert u_new U, (u : Set V) ⊆ G.zeroForcingClosure (insert z S) := by
  classical
  let allU := triangleUnits G ∪ diamondUnits G
  have hex_out : ∃ u₀ ∈ allU, u₀ ∉ U := by
    by_contra hnone; push Not at hnone
    exact hU_ne (Finset.Subset.antisymm hU_sub hnone)
  obtain ⟨u₀, hu₀_all, hu₀_notU⟩ := hex_out
  have hu₀_card : 0 < u₀.card := by
    rcases Finset.mem_union.mp hu₀_all with ht | hd
    · rw [((mem_triangleUnits_iff G u₀).mp ht).card_eq]; omega
    · rw [((mem_diamondUnits_iff G u₀).mp hd).card_eq]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hu₀_card
  obtain ⟨u_start, hu_start⟩ := hU_ne_empty
  have hu_start_all : u_start ∈ allU := hU_sub hu_start
  have hu_start_card : 0 < u_start.card := by
    rcases Finset.mem_union.mp hu_start_all with ht | hd
    · rw [((mem_triangleUnits_iff G u_start).mp ht).card_eq]; omega
    · rw [((mem_diamondUnits_iff G u_start).mp hd).card_eq]; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hu_start_card
  have hw₀_in : w₀ ∈ U.biUnion id := Finset.mem_biUnion.mpr ⟨u_start, hu_start, hw₀⟩
  have hv₀_not : v₀ ∉ U.biUnion id := by
    intro hm
    obtain ⟨u₁, hu₁, hv₀_u₁⟩ := Finset.mem_biUnion.mp hm
    have hdisj := pairwiseDisjoint_units hconn hclaw hcubic hnk4
      (Finset.mem_coe.mpr (hU_sub hu₁)) (Finset.mem_coe.mpr hu₀_all)
      (fun heq ↦ hu₀_notU (heq ▸ hu₁))
    exact Finset.disjoint_left.mp hdisj hv₀_u₁ hv₀
  have hex_edge : ∃ x y : V, G.Adj x y ∧ x ∈ U.biUnion id ∧ y ∉ U.biUnion id := by
    suffices hwalk : ∀ u w : V, G.Walk u w → u ∈ U.biUnion id → w ∉ U.biUnion id →
        ∃ x y : V, G.Adj x y ∧ x ∈ U.biUnion id ∧ y ∉ U.biUnion id from
      hwalk w₀ v₀ (Classical.choice (hconn w₀ v₀)) hw₀_in hv₀_not
    intro u w p; induction p with
    | nil => intro hu hw; exact absurd hu hw
    | @cons a b c hab _ ih =>
      intro ha hc
      by_cases hb : b ∈ U.biUnion id
      · exact ih hb hc
      · exact ⟨a, b, hab, ha, hb⟩
  obtain ⟨x, y, hxy, hx_bi, hy_bi⟩ := hex_edge
  obtain ⟨u_x, hu_x, hxu_x⟩ := Finset.mem_biUnion.mp hx_bi
  dsimp only [id] at hxu_x
  have hy_all : y ∈ allU.biUnion id := by
    rw [Finset.union_biUnion, biUnion_units_eq_univ hconn hclaw hcubic hnk4]
    exact Finset.mem_univ y
  obtain ⟨u_y, hu_y_all, hyu_y⟩ := Finset.mem_biUnion.mp hy_all
  dsimp only [id] at hyu_y
  have hu_y_notU : u_y ∉ U := fun hm ↦ hy_bi (Finset.mem_biUnion.mpr ⟨u_y, hm, hyu_y⟩)
  have hy_not_ux : y ∉ u_x := fun hm ↦ hy_bi (Finset.mem_biUnion.mpr ⟨u_x, hu_x, hm⟩)
  have hy_cl_S : y ∈ G.zeroForcingClosure S := by
    refine mem_zeroForcingClosure_of_neighbors (hU_cl u_x hu_x hxu_x) hxy fun w hxw hwy ↦ ?_
    rcases Finset.mem_union.mp (hU_sub hu_x) with ht | hd
    · have htri := (mem_triangleUnits_iff G u_x).mp ht
      have hux_sub : u_x \ {x} ⊆ G.neighborFinset x := by
        intro q hq
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]
        exact htri.1.isClique hxu_x hq.1 (Ne.symm hq.2)
      have hcard_eq : (u_x \ {x}).card = (G.neighborFinset x \ {y}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxu_x), htri.card_eq,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            ((mem_neighborFinset G x y).mpr hxy)),
          card_neighborFinset_eq_degree, hcubic x, Finset.card_singleton, Finset.card_singleton]
      have hsub_sdiff : u_x \ {x} ⊆ G.neighborFinset x \ {y} := by
        intro r hr; rw [Finset.mem_sdiff, Finset.mem_singleton] at hr ⊢
        exact ⟨hux_sub (Finset.mem_sdiff.mpr ⟨hr.1, Finset.notMem_singleton.mpr hr.2⟩),
          fun hry ↦ hy_not_ux (hry ▸ hr.1)⟩
      have heq_sdiff := Finset.eq_of_subset_of_card_le hsub_sdiff hcard_eq.ge
      have hw_sdiff : w ∈ G.neighborFinset x \ {y} :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x w).mpr hxw, Finset.notMem_singleton.mpr hwy⟩
      rw [← heq_sdiff, Finset.mem_sdiff] at hw_sdiff
      exact hU_cl u_x hu_x hw_sdiff.1
    · obtain ⟨e⟩ := (mem_diamondUnits_iff G u_x).mp hd
      have hdeg_in : 2 ≤ (G.neighborFinset x ∩ u_x).card := by
        generalize hjx_def : e.symm ⟨x, hxu_x⟩ = jx
        have hjx : (e jx).1 = x := by
          rw [← hjx_def]; exact congrArg Subtype.val (e.apply_symm_apply _)
        have hex_pair : ∃ p q : Fin 4, p ≠ q ∧
            SimpleGraph.diamondGraph.Adj jx p ∧ SimpleGraph.diamondGraph.Adj jx q := by
          fin_cases jx <;>
            first | exact ⟨1, 2, by decide, by decide, by decide⟩ |
              exact ⟨0, 3, by decide, by decide, by decide⟩
        obtain ⟨p, q, hpq, hjp, hjq⟩ := hex_pair
        have hsub_p : ({(e p).1, (e q).1} : Finset V) ⊆ G.neighborFinset x ∩ u_x := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rw [Finset.mem_inter, mem_neighborFinset]
          rcases hr with rfl | rfl
          · exact ⟨hjx ▸ e.map_adj_iff.mpr hjp, (e p).2⟩
          · exact ⟨hjx ▸ e.map_adj_iff.mpr hjq, (e q).2⟩
        exact (Finset.card_pair (fun h ↦ hpq (e.injective (Subtype.ext h)))).symm.trans_le
          (Finset.card_le_card hsub_p)
      have hsub_inter : G.neighborFinset x ∩ u_x ⊆ G.neighborFinset x \ {y} := by
        intro r hr; rw [Finset.mem_inter] at hr
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hr.1, fun hry ↦ hy_not_ux (hry ▸ hr.2)⟩
      have heq_inter := Finset.eq_of_subset_of_card_le hsub_inter (by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            ((mem_neighborFinset G x y).mpr hxy)),
          card_neighborFinset_eq_degree, hcubic x, Finset.card_singleton]
        omega)
      have hw_sdiff : w ∈ G.neighborFinset x \ {y} :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x w).mpr hxw, Finset.notMem_singleton.mpr hwy⟩
      rw [← heq_inter, Finset.mem_inter] at hw_sdiff
      exact hU_cl u_x hu_x hw_sdiff.2
  rcases Finset.mem_union.mp hu_y_all with ht | hd
  · have htri := (mem_triangleUnits_iff G u_y).mp ht
    obtain ⟨z₁, z₂, hz12, herase⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hyu_y, htri.card_eq])
    have huy_eq : u_y = {y, z₁, z₂} := by
      rw [← Finset.insert_erase hyu_y, herase]
    have hyz1 : y ≠ z₁ :=
      (Finset.mem_erase.mp (by rw [herase]; exact Finset.mem_insert_self z₁ {z₂})).1.symm
    have hyz2 : y ≠ z₂ :=
      (Finset.mem_erase.mp
        (by rw [herase]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))).1.symm
    have hz1_mem : z₁ ∈ u_y := by rw [huy_eq]; simp
    have hz2_mem : z₂ ∈ u_y := by rw [huy_eq]; simp
    have hx_not_uy : x ∉ u_y := fun hm ↦ by
      have hdisj := pairwiseDisjoint_units hconn hclaw hcubic hnk4
        (Finset.mem_coe.mpr (hU_sub hu_x)) (Finset.mem_coe.mpr hu_y_all)
        (fun h ↦ hu_y_notU (h ▸ hu_x))
      exact Finset.disjoint_left.mp hdisj hxu_x hm
    have hNy : G.neighborFinset y = {z₁, z₂, x} :=
      neighborFinset_eq_triple_q1 hcubic
        (htri.1.isClique hyu_y hz1_mem hyz1)
        (htri.1.isClique hyu_y hz2_mem hyz2) hxy.symm hz12
        (fun h ↦ hx_not_uy (h ▸ hz1_mem)) (fun h ↦ hx_not_uy (h ▸ hz2_mem))
    refine ⟨u_y, z₁, hu_y_all, hu_y_notU, fun u hu ↦ ?_⟩
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | huU
    · have hz1_cl : z₁ ∈ G.zeroForcingClosure (insert z₁ S) :=
        G.subset_zeroForcingClosure _ (Set.mem_insert z₁ S)
      have hy_cl : y ∈ G.zeroForcingClosure (insert z₁ S) :=
        G.zeroForcingClosure_mono (Set.subset_insert z₁ S) hy_cl_S
      have hx_cl : x ∈ G.zeroForcingClosure (insert z₁ S) :=
        G.zeroForcingClosure_mono (Set.subset_insert z₁ S) (hU_cl u_x hu_x hxu_x)
      have hz2_cl : z₂ ∈ G.zeroForcingClosure (insert z₁ S) := by
        refine mem_zeroForcingClosure_of_neighbors hy_cl
          (htri.1.isClique hyu_y hz2_mem hyz2) fun w hyw hwz2 ↦ ?_
        have hw_in : w ∈ ({z₁, z₂, x} : Finset V) := hNy ▸ (mem_neighborFinset G y w).mpr hyw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact hz1_cl
        · exact absurd rfl hwz2
        · exact hx_cl
      intro q hq; rw [Finset.mem_coe, huy_eq] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    · exact (hU_cl u huU).trans (G.zeroForcingClosure_mono (Set.subset_insert z₁ S))
  · have hdiam := (mem_diamondUnits_iff G u_y).mp hd
    obtain ⟨e⟩ := hdiam
    generalize hjy_def : e.symm ⟨y, hyu_y⟩ = jy
    have hjy : (e jy).1 = y := by
      rw [← hjy_def]; exact congrArg Subtype.val (e.apply_symm_apply _)
    have hx_not_uy : x ∉ u_y := fun hm ↦ by
      have hdisj := pairwiseDisjoint_units hconn hclaw hcubic hnk4
        (Finset.mem_coe.mpr (hU_sub hu_x)) (Finset.mem_coe.mpr hu_y_all)
        (fun h ↦ hu_y_notU (h ▸ hu_x))
      exact Finset.disjoint_left.mp hdisj hxu_x hm
    have hjy_tip : jy = 0 ∨ jy = 3 := by
      fin_cases jy
      · exact Or.inl rfl
      · exfalso
        have hN1 : G.neighborFinset y = {(e 0).1, (e 2).1, (e 3).1} :=
          neighborFinset_eq_triple_q1 hcubic
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 0))
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 2))
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 3))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
        have hxin : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hxy.symm
        rw [hN1] at hxin; simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
        rcases hxin with rfl | rfl | rfl <;> exact hx_not_uy (e _).2
      · exfalso
        have hN2 : G.neighborFinset y = {(e 0).1, (e 1).1, (e 3).1} :=
          neighborFinset_eq_triple_q1 hcubic
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 2 0))
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 2 1))
            (hjy ▸ e.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 2 3))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
            (fun h ↦ by cases (e.injective (Subtype.ext h)))
        have hxin : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hxy.symm
        rw [hN2] at hxin; simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
        rcases hxin with rfl | rfl | rfl <;> exact hx_not_uy (e _).2
      · exact Or.inr rfl
    let h₁ := (e 1).1; let h₂ := (e 2).1
    let y' := if jy = 0 then (e 3).1 else (e 0).1
    have huy_eq : u_y = {(e 0).1, (e 1).1, (e 2).1, (e 3).1} := by
      ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · have hjq := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
        generalize e.symm ⟨q, hq⟩ = r at hjq; fin_cases r <;> simp_all
      · rcases hq with rfl | rfl | rfl | rfl <;> exact (e _).2
    have hadj_yh1 : G.Adj y h₁ := by
      rcases hjy_tip with h0 | h3
      · rw [← hjy, h0]; exact e.map_adj_iff.mpr (by decide)
      · rw [← hjy, h3]; exact e.map_adj_iff.mpr (by decide)
    have hadj_yh2 : G.Adj y h₂ := by
      rcases hjy_tip with h0 | h3
      · rw [← hjy, h0]; exact e.map_adj_iff.mpr (by decide)
      · rw [← hjy, h3]; exact e.map_adj_iff.mpr (by decide)
    have hadj_h1h2 : G.Adj h₁ h₂ := e.map_adj_iff.mpr (by decide)
    have hadj_h1y' : G.Adj h₁ y' := by
      rcases hjy_tip with h0 | h3
      · simp only [y', h0, ↓reduceIte, h₁]; exact e.map_adj_iff.mpr (by decide)
      · simp only [y', h3, Fin.reduceEq, ↓reduceIte, h₁]; exact e.map_adj_iff.mpr (by decide)
    have hNy : G.neighborFinset y = {h₁, h₂, x} :=
      neighborFinset_eq_triple_q1 hcubic hadj_yh1 hadj_yh2 hxy.symm
        (fun h ↦ by cases (e.injective (Subtype.ext h)))
        (fun h ↦ hx_not_uy (h ▸ (e 1).2))
        (fun h ↦ hx_not_uy (h ▸ (e 2).2))
    have hNh1 : G.neighborFinset h₁ = {y, y', h₂} := by
      rcases hjy_tip with h0 | h3
      · have heq_y : y = (e 0).1 := by rw [← hjy, h0]
        simp only [y', h0, ↓reduceIte, heq_y]
        exact neighborFinset_eq_triple_q1 hcubic
          (e.map_adj_iff.mpr (by decide)) (e.map_adj_iff.mpr (by decide)) hadj_h1h2
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
      · have heq_y : y = (e 3).1 := by rw [← hjy, h3]
        simp only [y', h3, Fin.reduceEq, ↓reduceIte, heq_y]
        exact neighborFinset_eq_triple_q1 hcubic
          (e.map_adj_iff.mpr (by decide)) (e.map_adj_iff.mpr (by decide)) hadj_h1h2
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
          (fun h ↦ by cases (e.injective (Subtype.ext h)))
    refine ⟨u_y, h₁, hu_y_all, hu_y_notU, fun u hu ↦ ?_⟩
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | huU
    · have hh1_cl : h₁ ∈ G.zeroForcingClosure (insert h₁ S) :=
        G.subset_zeroForcingClosure _ (Set.mem_insert h₁ S)
      have hy_cl : y ∈ G.zeroForcingClosure (insert h₁ S) :=
        G.zeroForcingClosure_mono (Set.subset_insert h₁ S) hy_cl_S
      have hx_cl : x ∈ G.zeroForcingClosure (insert h₁ S) :=
        G.zeroForcingClosure_mono (Set.subset_insert h₁ S) (hU_cl u_x hu_x hxu_x)
      have hh2_cl : h₂ ∈ G.zeroForcingClosure (insert h₁ S) := by
        refine mem_zeroForcingClosure_of_neighbors hy_cl hadj_yh2 fun w hyw hwh2 ↦ ?_
        have hw_in : w ∈ ({h₁, h₂, x} : Finset V) := hNy ▸ (mem_neighborFinset G y w).mpr hyw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact hh1_cl
        · exact absurd rfl hwh2
        · exact hx_cl
      have hy'_cl : y' ∈ G.zeroForcingClosure (insert h₁ S) := by
        refine mem_zeroForcingClosure_of_neighbors hh1_cl hadj_h1y' fun w hh1w hwy' ↦ ?_
        have hw_in : w ∈ ({y, y', h₂} : Finset V) := hNh1 ▸ (mem_neighborFinset G h₁ w).mpr hh1w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact hy_cl
        · exact absurd rfl hwy'
        · exact hh2_cl
      intro q hq; rw [Finset.mem_coe, huy_eq] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hjy_tip with h0 | h3
      · simp only [y', h0, ↓reduceIte] at hy'_cl
        have hy0 : (e 0).1 = y := by rw [← hjy, h0]
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hy0]; exact hy_cl
        · exact hh1_cl
        · exact hh2_cl
        · exact hy'_cl
      · simp only [y', h3, Fin.reduceEq, ↓reduceIte] at hy'_cl
        have hy3 : (e 3).1 = y := by rw [← hjy, h3]
        rcases hq with rfl | rfl | rfl | rfl
        · exact hy'_cl
        · exact hh1_cl
        · exact hh2_cl
        · rw [hy3]; exact hy_cl
    · exact (hU_cl u huU).trans (G.zeroForcingClosure_mono (Set.subset_insert h₁ S))

/-- **Case 3, Subcase II zero forcing upper bound (lines 591–600)**: if a finite connected
claw-free cubic graph `G ≇ K₄` contains a diamond bracelet, then
$Z(G) \le T + D + 1$. -/
theorem zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_hasDiamondBracelet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hbr : HasDiamondBracelet G) :
    G.zeroForcingNumber ≤ triangleUnitCount G + diamondUnitCount G + 1 := by
  classical
  obtain ⟨k, hk, ⟨f⟩⟩ := hbr
  let a := f (.inl 0); let b := f (.inl 1); let c := f (.inl 2)
  let T₁ : Finset V := {a, b, c}
  let tipA : Fin k → V := fun i ↦ f (.inr (i, 0))
  let tipB : Fin k → V := fun i ↦ f (.inr (i, 1))
  let hubC : Fin k → V := fun i ↦ f (.inr (i, 2))
  let hubD : Fin k → V := fun i ↦ f (.inr (i, 3))
  let D : Fin k → Finset V := fun i ↦ {tipA i, tipB i, hubC i, hubD i}
  have hT₁_unit : IsTriangleUnit G T₁ := diamondBracelet_triangle_isTriangleUnit hcubic hk f
  have hD_unit : ∀ i : Fin k, IsDiamondUnit G (D i) :=
    fun i ↦ diamondBracelet_diamond_isDiamondUnit f i
  have hD_inj : Function.Injective D := by
    intro i j hij
    have hm : tipA i ∈ D j := hij ▸ (by simp [D])
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact congrArg Prod.fst (Sum.inr.inj (f.injective h))
    · cases congrArg Prod.snd (Sum.inr.inj (f.injective h))
    · cases congrArg Prod.snd (Sum.inr.inj (f.injective h))
    · cases congrArg Prod.snd (Sum.inr.inj (f.injective h))
  let i0 : Fin k := ⟨0, hk⟩
  let ik : Fin k := ⟨k - 1, by omega⟩
  let S₀_fin : Finset V :=
    {tipA i0, tipB i0, hubD i0} ∪
      (Finset.univ.filter fun i : Fin k ↦ 0 < i.val).image hubC
  have hS₀_card : S₀_fin.card ≤ k + 2 := by
    calc S₀_fin.card
        ≤ ({tipA i0, tipB i0, hubD i0} : Finset V).card +
            ((Finset.univ.filter fun i : Fin k ↦ 0 < i.val).image hubC).card :=
          Finset.card_union_le _ _
      _ ≤ 3 + (Finset.univ.filter fun i : Fin k ↦ 0 < i.val).card := by
          gcongr
          · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
          · exact Finset.card_image_le
      _ ≤ k + 2 := by
          have hsub : Finset.univ.filter (fun i : Fin k ↦ 0 < i.val) ⊆ Finset.univ.erase i0 := by
            intro i hi
            rw [Finset.mem_filter] at hi
            exact Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hi; simp [i0] at hi, Finset.mem_univ i⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            at hle
          omega
  let C := G.zeroForcingClosure (S₀_fin : Set V)
  have hNhC : ∀ i : Fin k, G.neighborFinset (hubC i) = {tipA i, tipB i, hubD i} := by
    intro i
    exact neighborFinset_eq_triple_q1 hcubic
      (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
      (f.map_adj_iff.mpr (by simp))
      (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
  have hNhD : ∀ i : Fin k, G.neighborFinset (hubD i) = {tipA i, tipB i, hubC i} := by
    intro i
    exact neighborFinset_eq_triple_q1 hcubic
      (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
      (f.map_adj_iff.mpr (by simp))
      (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
  have hD0_sub : (D i0 : Set V) ⊆ C := by
    have ha0 : tipA i0 ∈ C := G.subset_zeroForcingClosure _ (by simp [S₀_fin])
    have hb0 : tipB i0 ∈ C := G.subset_zeroForcingClosure _ (by simp [S₀_fin])
    have hd0 : hubD i0 ∈ C := G.subset_zeroForcingClosure _ (by simp [S₀_fin])
    have hc0 : hubC i0 ∈ C := by
      refine mem_zeroForcingClosure_of_neighbors hd0 (f.map_adj_iff.mpr (by simp))
        fun w hdw hwc ↦ ?_
      have hw_in : w ∈ ({tipA i0, tipB i0, hubC i0} : Finset V) :=
        hNhD i0 ▸ (mem_neighborFinset G _ w).mpr hdw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · exact ha0
      · exact hb0
      · exact absurd rfl hwc
    intro q hq; rw [Finset.mem_coe] at hq
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hDi_sub : ∀ r (hr : r < k), (D ⟨r, hr⟩ : Set V) ⊆ C := by
    intro r; induction r with
    | zero => intro _; exact hD0_sub
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      let ir : Fin k := ⟨r, by omega⟩
      let ir1 : Fin k := ⟨r + 1, hr⟩
      have har : tipA ir ∈ C := hprev (by simp [D, ir])
      have hcr : hubC ir ∈ C := hprev (by simp [D, ir])
      have hdr : hubD ir ∈ C := hprev (by simp [D, ir])
      have hNar : G.neighborFinset (tipA ir) = {hubC ir, hubD ir, tipB ir1} :=
        neighborFinset_eq_triple_q1 hcubic
          (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
          (f.map_adj_iff.mpr (by simp [ir, ir1]))
          (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
      have hbr1 : tipB ir1 ∈ C := by
        refine mem_zeroForcingClosure_of_neighbors har
          (f.map_adj_iff.mpr (by simp [ir, ir1])) fun w hw hwb ↦ ?_
        have hw_in : w ∈ ({hubC ir, hubD ir, tipB ir1} : Finset V) :=
          hNar ▸ (mem_neighborFinset G _ w).mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact hcr
        · exact hdr
        · exact absurd rfl hwb
      have hcr1 : hubC ir1 ∈ C := by
        refine G.subset_zeroForcingClosure _ ?_
        simp only [S₀_fin, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨ir1, by dsimp [ir1]; omega, rfl⟩
      have hNbr1 : G.neighborFinset (tipB ir1) = {hubC ir1, hubD ir1, tipA ir} :=
        neighborFinset_eq_triple_q1 hcubic
          (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
          (f.map_adj_iff.mpr (by simp [ir, ir1]))
          (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
      have hdr1 : hubD ir1 ∈ C := by
        refine mem_zeroForcingClosure_of_neighbors hbr1
          (f.map_adj_iff.mpr (by simp)) fun w hw hwd ↦ ?_
        have hw_in : w ∈ ({hubC ir1, hubD ir1, tipA ir} : Finset V) :=
          hNbr1 ▸ (mem_neighborFinset G _ w).mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact hcr1
        · exact absurd rfl hwd
        · exact har
      have har1 : tipA ir1 ∈ C := by
        refine mem_zeroForcingClosure_of_neighbors hdr1
          (f.map_adj_iff.mpr (by simp)) fun w hw hwa ↦ ?_
        have hw_in : w ∈ ({tipA ir1, tipB ir1, hubC ir1} : Finset V) :=
          hNhD ir1 ▸ (mem_neighborFinset G _ w).mpr hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact absurd rfl hwa
        · exact hbr1
        · exact hcr1
      intro q hq; rw [Finset.mem_coe] at hq
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hT₁_sub : (T₁ : Set V) ⊆ C := by
    have hDk := hDi_sub (k - 1) (by omega)
    have hak : tipA ik ∈ C := hDk (by simp [D, ik])
    have hck : hubC ik ∈ C := hDk (by simp [D, ik])
    have hdk : hubD ik ∈ C := hDk (by simp [D, ik])
    have hNak : G.neighborFinset (tipA ik) = {hubC ik, hubD ik, a} :=
      neighborFinset_eq_triple_q1 hcubic
        (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
        (f.map_adj_iff.mpr (by simp [ik]; omega))
        (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
    have ha_cl : a ∈ C := by
      refine mem_zeroForcingClosure_of_neighbors hak
        (f.map_adj_iff.mpr (by simp [ik]; omega)) fun w hw hwa ↦ ?_
      have hw_in : w ∈ ({hubC ik, hubD ik, a} : Finset V) :=
        hNak ▸ (mem_neighborFinset G _ w).mpr hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · exact hck
      · exact hdk
      · exact absurd rfl hwa
    have hb0 : tipB i0 ∈ C := hD0_sub (by simp [D])
    have hc0 : hubC i0 ∈ C := hD0_sub (by simp [D])
    have hd0 : hubD i0 ∈ C := hD0_sub (by simp [D])
    have hNb0 : G.neighborFinset (tipB i0) = {hubC i0, hubD i0, b} :=
      neighborFinset_eq_triple_q1 hcubic
        (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
        (f.map_adj_iff.mpr (by simp [i0]))
        (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
    have hb_cl : b ∈ C := by
      refine mem_zeroForcingClosure_of_neighbors hb0
        (f.map_adj_iff.mpr (by simp [i0])) fun w hw hwb ↦ ?_
      have hw_in : w ∈ ({hubC i0, hubD i0, b} : Finset V) :=
        hNb0 ▸ (mem_neighborFinset G _ w).mpr hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · exact hc0
      · exact hd0
      · exact absurd rfl hwb
    have hNa : G.neighborFinset a = {b, c, tipA ik} :=
      neighborFinset_eq_triple_q1 hcubic
        (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
        (f.map_adj_iff.mpr (by simp [ik]; omega))
        (f.injective.ne (by simp)) (f.injective.ne (by simp)) (f.injective.ne (by simp))
    have hc_cl : c ∈ C := by
      refine mem_zeroForcingClosure_of_neighbors ha_cl
        (f.map_adj_iff.mpr (by simp)) fun w hw hwc ↦ ?_
      have hw_in : w ∈ ({b, c, tipA ik} : Finset V) :=
        hNa ▸ (mem_neighborFinset G _ w).mpr hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · exact hb_cl
      · exact absurd rfl hwc
      · exact hak
    intro q hq; rw [Finset.mem_coe] at hq
    simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  let allU := triangleUnits G ∪ diamondUnits G
  let U₀ : Finset (Finset V) := insert T₁ (Finset.univ.image D)
  let wt : Finset V → ℕ := fun u ↦ if u = T₁ then 0 else if u = D i0 then 3 else 1
  have hT₁_ne_D : ∀ i : Fin k, T₁ ≠ D i := fun i h ↦ by
    have := congrArg Finset.card h; rw [hT₁_unit.card_eq, (hD_unit i).card_eq] at this; omega
  have hU₀_sub : U₀ ⊆ allU := by
    intro u hu
    simp only [U₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with rfl | ⟨i, rfl⟩
    · exact Finset.mem_union_left _ ((mem_triangleUnits_iff G T₁).mpr hT₁_unit)
    · exact Finset.mem_union_right _ ((mem_diamondUnits_iff G (D i)).mpr (hD_unit i))
  have hwt_U₀ : ∑ u ∈ U₀, wt u = k + 2 := by
    have hT₁_not_img : T₁ ∉ Finset.univ.image D := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩; exact hT₁_ne_D i hi.symm
    rw [Finset.sum_insert hT₁_not_img, Finset.sum_image (fun i _ j _ h ↦ hD_inj h)]
    have hwt_T₁ : wt T₁ = 0 := by simp [wt]
    rw [hwt_T₁, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hwt_D0 : wt (D i0) = 3 := by simp [wt, (hT₁_ne_D i0).symm]
    have hwt_rest : ∑ i ∈ Finset.univ.erase i0, wt (D i) = k - 1 := by
      have hterm : ∀ i ∈ Finset.univ.erase i0, wt (D i) = 1 := by
        intro i hi
        have hne0 : D i ≠ D i0 := fun h ↦ (Finset.ne_of_mem_erase hi) (hD_inj h)
        simp [wt, (hT₁_ne_D i).symm, hne0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hwt_D0, hwt_rest]; omega
  have hwt_all : ∑ u ∈ allU, wt u = triangleUnitCount G + diamondUnitCount G + 1 := by
    have hT₁_all : T₁ ∈ allU := hU₀_sub (by simp [U₀])
    have hD0_all : D i0 ∈ allU := hU₀_sub (by simp [U₀])
    have hD0_er : D i0 ∈ allU.erase T₁ :=
      Finset.mem_erase.mpr ⟨(hT₁_ne_D i0).symm, hD0_all⟩
    rw [← Finset.add_sum_erase _ _ hT₁_all, ← Finset.add_sum_erase _ _ hD0_er]
    have hwt_T₁ : wt T₁ = 0 := by simp [wt]
    have hwt_D0 : wt (D i0) = 3 := by simp [wt, (hT₁_ne_D i0).symm]
    have hrest : ∑ u ∈ (allU.erase T₁).erase (D i0), wt u = allU.card - 2 := by
      have hterm : ∀ u ∈ (allU.erase T₁).erase (D i0), wt u = 1 := by
        intro u hu
        rw [Finset.mem_erase, Finset.mem_erase] at hu
        simp [wt, hu.1, hu.2.1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hD0_er, Finset.card_erase_of_mem hT₁_all]
      omega
    have hdisj : Disjoint (triangleUnits G) (diamondUnits G) := by
      rw [Finset.disjoint_left]; intro u ht hd
      have h3 := ((mem_triangleUnits_iff G u).mp ht).card_eq
      have h4 := ((mem_diamondUnits_iff G u).mp hd).card_eq
      omega
    have hall_card : allU.card = triangleUnitCount G + diamondUnitCount G := by
      rw [Finset.card_union_of_disjoint hdisj, triangleUnitCount_def, diamondUnitCount_def]
    have h2le : 2 ≤ allU.card := by
      have := Finset.card_le_card hU₀_sub
      have hU₀_card : U₀.card = k + 1 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩; exact hT₁_ne_D i hi.symm),
          Finset.card_image_of_injective _ hD_inj, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hwt_T₁, hwt_D0, hrest, hall_card]; omega
  suffices hstep : ∀ (n : ℕ) (U : Finset (Finset V)) (S : Set V),
      U ⊆ allU → U₀ ⊆ U → (∀ u ∈ U, (u : Set V) ⊆ G.zeroForcingClosure S) →
      S.ncard ≤ ∑ u ∈ U, wt u → allU.card - U.card ≤ n →
      ∃ S_final : Set V, G.IsZeroForcingSet S_final ∧ S_final.ncard ≤ ∑ u ∈ allU, wt u by
    obtain ⟨Sf, hSf_zf, hSf_card⟩ := hstep (allU.card - U₀.card) U₀ (S₀_fin : Set V) hU₀_sub
      Finset.Subset.rfl
      (fun u hu ↦ by
        simp only [U₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
        rcases hu with rfl | ⟨i, rfl⟩
        · exact hT₁_sub
        · exact hDi_sub i.val i.isLt)
      (by rw [Set.ncard_coe_finset, hwt_U₀]; exact hS₀_card) le_rfl
    exact (G.zeroForcingNumber_le_of_isZeroForcingSet hSf_zf).trans (hwt_all ▸ hSf_card)
  intro n; induction n with
  | zero =>
    intro U S hU_sub _ hU_cl hS_le hdiff
    have hU_eq : U = allU := Finset.eq_of_subset_of_card_le hU_sub (by omega)
    refine ⟨S, ?_, hU_eq ▸ hS_le⟩
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    intro v
    have hv_all : v ∈ allU.biUnion id := by
      rw [Finset.union_biUnion, biUnion_units_eq_univ hconn hclaw hcubic hnk4]
      exact Finset.mem_univ v
    obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv_all
    exact hU_cl u (hU_eq ▸ hu) hvu
  | succ n ih =>
    intro U S hU_sub hU₀_in hU_cl hS_le hdiff
    by_cases hU_eq : U = allU
    · refine ⟨S, ?_, hU_eq ▸ hS_le⟩
      rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
      intro v
      have hv_all : v ∈ allU.biUnion id := by
        rw [Finset.union_biUnion, biUnion_units_eq_univ hconn hclaw hcubic hnk4]
        exact Finset.mem_univ v
      obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv_all
      exact hU_cl u (hU_eq ▸ hu) hvu
    · obtain ⟨u_new, z, hu_new_all, hu_new_notU, hcl_new⟩ :=
        exists_unit_forcing_step hconn hclaw hcubic hnk4 hU_sub hU_eq
          ⟨T₁, hU₀_in (by simp [U₀])⟩ hU_cl
      have hU'_sub : insert u_new U ⊆ allU := Finset.insert_subset hu_new_all hU_sub
      have hU'_card : (insert u_new U).card = U.card + 1 := Finset.card_insert_of_notMem hu_new_notU
      have hS'_le : (insert z S).ncard ≤ ∑ u ∈ insert u_new U, wt u := by
        rw [Finset.sum_insert hu_new_notU]
        have hwt_pos : 1 ≤ wt u_new := by
          have hneT : u_new ≠ T₁ := fun h ↦ hu_new_notU (h ▸ hU₀_in (by simp [U₀]))
          have hneD : u_new ≠ D i0 := fun h ↦ hu_new_notU (h ▸ hU₀_in (by simp [U₀]))
          simp [wt, hneT, hneD]
        exact (Set.ncard_insert_le z S).trans (by omega)
      exact ih (insert u_new U) (insert z S) hU'_sub
        (hU₀_in.trans (Finset.subset_insert _ _)) hcl_new hS'_le (by omega)

/-- **Case 3, Subcase II (lines 591–600)**: if a finite connected claw-free cubic graph
`G ≇ K₄` contains a diamond bracelet, then $Z(G) \le \alpha(G)$. -/
theorem zeroForcingNumber_le_indepNum_of_hasDiamondBracelet
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hbr : HasDiamondBracelet G) :
    G.zeroForcingNumber ≤ G.indepNum := by
  classical
  obtain ⟨k, hk, ⟨f⟩⟩ := hbr
  have hD_pos : 0 < diamondUnitCount G := by
    rw [diamondUnitCount_def]
    exact Finset.card_pos.mpr ⟨_, (mem_diamondUnits_iff G _).mpr
      (diamondBracelet_diamond_isDiamondUnit f ⟨0, hk⟩)⟩
  exact (zeroForcingNumber_le_triangleUnitCount_add_diamondUnitCount_add_one_of_hasDiamondBracelet
    hconn hclaw hcubic hnk4 ⟨k, hk, ⟨f⟩⟩).trans
    (triangleUnitCount_add_diamondUnitCount_add_one_le_indepNum hconn hclaw hcubic hnk4 hD_pos)

end MixedUnitsWithBracelet

end Papers.arxiv_2607_12890
