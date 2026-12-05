module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Baldassarri, Maike C. de Jongh,
   "Optimal strategies for controlled growth in metastable Kawasaki dynamics", arXiv:2603.18903,
   https://arxiv.org/abs/2603.18903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_18903.IsingKawasaki
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
# Interior `2 × 2` Robustness and Microscopic Ising MDP Actions/Rewards

Proves `isRobust_of_interior_two_by_two` (interior $2 \times 2$ square clusters are robust under
open boundary conditions for $L \ge 3$, $U > 0$, $\frac{3}{2}U < \Delta < 2U$) and formalizes the
microscopic Kawasaki MDP action space `microActionSpace`, post-decision updates
`postDecisionConfig`, and reward functions `microReward1` ($r_1$) and `microReward2` ($r_2$)
(Section 2.2).
-/

namespace Papers.arxiv_2603_18903

open Finset

public section

/-! ## 7. Sharp Characterization of Robust Configurations -/

private theorem clusterConnected_symm {L : ℕ} {η : Config L} {x y : Box L}
    (h : ClusterConnected L η x y) : ClusterConnected L η y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head
        ⟨hstep.2.1, hstep.1, by rw [manhattanDist_symm]; exact hstep.2.2⟩ ih

theorem hasUniqueCluster_of_rect {L : ℕ} {η : Config L} {x₀ x₁ y₀ y₁ : ℕ}
    (hx01 : x₀ ≤ x₁) (hx1 : x₁ ≤ L) (hy01 : y₀ ≤ y₁) (hy1 : y₁ ≤ L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₁ ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₁)) :
    HasUniqueCluster L η := by
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  have hp00 : p00 ∈ occupiedSites L η :=
    mem_occupiedSites.mpr ((hrect p00).mpr (by simp [p00]; omega))
  have hto_base : ∀ z ∈ occupiedSites L η, ClusterConnected L η z p00 := by
    intro z hz; have hz_r := (hrect z).mp (mem_occupiedSites.mp hz)
    have hhoriz : ∀ d : ℕ, ∀ a : Fin (L + 1), a.val = x₀ + d → x₀ + d ≤ x₁ →
        ClusterConnected L η (a, z.2) (⟨x₀, by omega⟩, z.2) := by
      intro d; induction d with
      | zero => intro a ha _; rw [show a = ⟨x₀, by omega⟩ from Fin.ext (by omega)]; exact .refl
      | succ d ihd =>
          intro a ha hle; let a' : Fin (L + 1) := ⟨x₀ + d, by omega⟩
          exact Relation.ReflTransGen.head
            ⟨(hrect _).mpr (by simp [ha]; omega), (hrect _).mpr (by simp [a']; omega),
              by simp [manhattanDist_apply, a', ha]⟩ (ihd a' rfl (by omega))
    have hvert : ∀ d : ℕ, ∀ b : Fin (L + 1), b.val = y₀ + d → y₀ + d ≤ y₁ →
        ClusterConnected L η (⟨x₀, by omega⟩, b) p00 := by
      intro d; induction d with
      | zero => intro b hb _; rw [show b = ⟨y₀, by omega⟩ from Fin.ext (by omega)]; exact .refl
      | succ d ihd =>
          intro b hb hle; let b' : Fin (L + 1) := ⟨y₀ + d, by omega⟩
          exact Relation.ReflTransGen.head
            ⟨(hrect _).mpr (by simp [hb]; omega), (hrect _).mpr (by simp [b']; omega),
              by simp [manhattanDist_apply, b', hb]⟩ (ihd b' rfl (by omega))
    exact Relation.ReflTransGen.trans (hhoriz (z.1.val - x₀) z.1 (by omega) (by omega))
      (hvert (z.2.val - y₀) z.2 (by omega) (by omega))
  exact ⟨⟨p00, hp00⟩, fun x hx y hy ↦
    Relation.ReflTransGen.trans (hto_base x hx) (clusterConnected_symm (hto_base y hy))⟩

private theorem card_bondsIn_arith {bh bv nr nc ns : ℕ}
    (h_horiz : bh + nr ≤ ns) (h_vert : bv + nc ≤ ns)
    (hprod : ns ≤ nc * nr) (hcols_le : nc ≤ ns)
    (hpr : 1 ≤ nr) (hpc : 1 ≤ nc) :
    bh + bv ≤
      if ns ≤ 1 then 0 else if ns = 2 then 1 else if ns = 3 then 2
      else if ns = 4 then 4 else if ns = 5 then 5 else 3 * ns := by
  split_ifs with h1 h2 h3 h4 h5
  · omega
  · nlinarith
  · nlinarith
  · nlinarith
  · have hsq : 0 ≤ ((nr : ℤ) - (nc : ℤ)) ^ 2 := sq_nonneg _
    have hprod_z : (5 : ℤ) ≤ (nc : ℤ) * (nr : ℤ) := by
      exact_mod_cast (by omega : 5 ≤ nc * nr)
    have h5_z : (5 : ℤ) ≤ (nr : ℤ) + (nc : ℤ) := by
      rcases le_or_gt ((nr : ℤ) + (nc : ℤ)) 4 with _ | _ <;> nlinarith
    omega
  · omega
private theorem card_bondsIn_le {L : ℕ} (S : Finset (Box L)) :
    (Finset.univ.filter fun b : InteriorBond L ↦ ∀ x ∈ b.1, x ∈ S).card ≤
      if S.card ≤ 1 then 0 else if S.card = 2 then 1 else if S.card = 3 then 2
      else if S.card = 4 then 4 else if S.card = 5 then 5 else 3 * S.card := by
  classical
  let B : Finset (Box L) → Finset (InteriorBond L) :=
    fun T ↦ Finset.univ.filter fun b : InteriorBond L ↦ ∀ x ∈ b.1, x ∈ T
  change (B S).card ≤ _
  let isHoriz : InteriorBond L → Prop := fun b ↦
    Sym2.lift ⟨fun u v ↦ u.2 = v.2, fun _ _ ↦ propext eq_comm⟩ b.1
  have h_horiz_gen : ∀ T : Finset (Box L),
      ((B T).filter isHoriz).card + (T.image fun z ↦ z.2).card ≤ T.card := by
    intro T
    let Bh := (B T).filter isHoriz
    let rowsT := T.image fun z ↦ z.2
    let rightEnd : InteriorBond L → Box L := fun b ↦
      Sym2.lift ⟨fun u v ↦ if u.1.val < v.1.val ∨ (u.1.val = v.1.val ∧ u.2.val ≤ v.2.val)
        then v else u, fun u v ↦ by dsimp only; split_ifs <;> first | rfl | (ext <;> omega)⟩ b.1
    have hmem_T : ∀ b ∈ Bh, rightEnd b ∈ T := by
      intro ⟨e, _⟩ hb; induction e using Sym2.ind with
      | _ u v =>
        have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        dsimp only [rightEnd, Sym2.lift_mk]; split_ifs
        · exact hall v (Sym2.mem_mk_right _ _)
        · exact hall u (Sym2.mem_mk_left _ _)
    have hinj : Set.InjOn rightEnd Bh := by
      intro ⟨e₁, he₁⟩ hb₁ ⟨e₂, he₂⟩ hb₂ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [isInteriorBond_mk] at he₁ he₂
          have hy1 : u₁.2 = v₁.2 := (Finset.mem_filter.mp hb₁).2
          have hy2 : u₂.2 = v₂.2 := (Finset.mem_filter.mp hb₂).2
          dsimp only [rightEnd, Sym2.lift_mk] at heq
          have hd1 := he₁.2.2; have hd2 := he₂.2.2
          simp only [manhattanDist_apply, hy1, hy2] at hd1 hd2
          apply Subtype.ext; rw [Sym2.eq_iff]
          split_ifs at heq <;> simp only [Prod.ext_iff, Fin.ext_iff] at heq ⊢ <;> omega
    let leftMost : Fin (L + 1) → Box L := fun y ↦
      let Ry := T.filter fun z ↦ z.2 = y
      if h : Ry.Nonempty then
        (⟨(Ry.image fun z ↦ z.1.val).min' (h.image _), by
          rcases Finset.mem_image.mp
            (Finset.min'_mem (Ry.image fun w : Box L ↦ w.1.val) (h.image _)) with ⟨z, _, hzx⟩
          rw [← hzx]; exact z.1.isLt⟩, y)
      else (⟨0, Nat.zero_lt_succ L⟩, y)
    have hleft_mem : ∀ y ∈ rowsT, leftMost y ∈ T := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨z₀, hz₀, rfl⟩
      have hRy : (T.filter fun z ↦ z.2 = z₀.2).Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, rfl⟩⟩
      dsimp only [leftMost]; rw [dite_eq_left hRy]
      rcases Finset.mem_image.mp
        (Finset.min'_mem ((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val)
          (hRy.image _)) with ⟨z, hz, hzx⟩
      rcases Finset.mem_filter.mp hz with ⟨hzT, hzy⟩
      have hpt : (⟨((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val).min'
          (hRy.image _), by
        rcases Finset.mem_image.mp
          (Finset.min'_mem ((T.filter fun z ↦ z.2 = z₀.2).image fun w : Box L ↦ w.1.val)
            (hRy.image _)) with ⟨w, _, hwx⟩
        rw [← hwx]; exact w.1.isLt⟩, z₀.2) = z :=
        Prod.ext (Fin.ext hzx.symm) hzy.symm
      rw [hpt]; exact hzT
    have hleft_inj : Set.InjOn leftMost rowsT := by
      intro y₁ hy₁ y₂ hy₂ heq
      rcases Finset.mem_image.mp hy₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨z₂, hz₂, rfl⟩
      have h1 : (T.filter fun z ↦ z.2 = z₁.2).Nonempty := ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, rfl⟩⟩
      have h2 : (T.filter fun z ↦ z.2 = z₂.2).Nonempty := ⟨z₂, Finset.mem_filter.mpr ⟨hz₂, rfl⟩⟩
      dsimp only [leftMost] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact (Prod.ext_iff.mp heq).2
    have hdisj : Disjoint (Bh.image rightEnd) (rowsT.image leftMost) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨⟨e, he⟩, hb, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, hy, hly⟩
      rcases Finset.mem_image.mp hy with ⟨z₀, hz₀, rfl⟩
      have hRy : (T.filter fun w ↦ w.2 = z₀.2).Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, rfl⟩⟩
      dsimp only [leftMost] at hly; rw [dite_eq_left hRy] at hly
      induction e using Sym2.ind with
      | _ u v =>
        rw [isInteriorBond_mk] at he
        have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        have hyv : u.2 = v.2 := (Finset.mem_filter.mp hb).2
        have hd := he.2.2; simp only [manhattanDist_apply, hyv] at hd
        dsimp only [rightEnd, Sym2.lift_mk] at hly
        split_ifs at hly with huv
        · have hu_in : u ∈ T.filter fun w ↦ w.2 = z₀.2 := Finset.mem_filter.mpr
            ⟨hall u (Sym2.mem_mk_left _ _), hyv.trans (congrArg Prod.snd hly).symm⟩
          have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w : Box L ↦ w.1.val) hu_in)
          have h1 := congrArg (fun p : Box L ↦ p.1.val) hly; dsimp only at h1; omega
        · have hv_in : v ∈ T.filter fun w ↦ w.2 = z₀.2 := Finset.mem_filter.mpr
            ⟨hall v (Sym2.mem_mk_right _ _), hyv.symm.trans (congrArg Prod.snd hly).symm⟩
          have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w : Box L ↦ w.1.val) hv_in)
          have h1 := congrArg (fun p : Box L ↦ p.1.val) hly; dsimp only at h1; omega
    calc Bh.card + rowsT.card
        = (Bh.image rightEnd).card + (rowsT.image leftMost).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn hleft_inj]
      _ = (Bh.image rightEnd ∪ rowsT.image leftMost).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.union_subset
            (Finset.image_subset_iff.mpr hmem_T) (Finset.image_subset_iff.mpr hleft_mem))
  let B_h := (B S).filter isHoriz
  let B_v := (B S).filter fun b ↦ ¬ isHoriz b
  have hB_split : (B S).card = B_h.card + B_v.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext b; by_cases h : isHoriz b <;> simp [h]
  let rows := S.image fun z ↦ z.2
  let cols := S.image fun z ↦ z.1
  have h_horiz : B_h.card + rows.card ≤ S.card := h_horiz_gen S
  have h_vert : B_v.card + cols.card ≤ S.card := by
    let S' := S.image Prod.swap
    let swapBond : InteriorBond L → InteriorBond L := fun b ↦
      ⟨b.1.map Prod.swap, Sym2.recOnSubsingleton b.1 (fun u v h ↦ by
        change IsInteriorBond L s(Prod.swap u, Prod.swap v)
        rw [isInteriorBond_mk] at h ⊢
        simp only [mem_interiorBox, manhattanDist_apply, Prod.fst_swap, Prod.snd_swap] at h ⊢
        omega) b.2⟩
    have hBv_le : B_v.card ≤ ((B S').filter isHoriz).card := by
      refine Finset.card_le_card_of_injOn swapBond ?_ ?_
      · intro ⟨e, he⟩ hb; induction e using Sym2.ind with
        | _ u v =>
          rw [isInteriorBond_mk] at he
          have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          have hne_y : u.2.val ≠ v.2.val := Fin.val_ne_of_ne (Finset.mem_filter.mp hb).2
          have hd := he.2.2; simp only [manhattanDist_apply] at hd
          dsimp only [B, S', isHoriz, swapBond]
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩,
              Fin.ext (by change u.1.val = v.1.val; omega)⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact Finset.mem_image_of_mem _ (hall u (Sym2.mem_mk_left _ _))
          · exact Finset.mem_image_of_mem _ (hall v (Sym2.mem_mk_right _ _))
      · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ heq; apply Subtype.ext
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have h2 := congrArg (Sym2.map Prod.swap) (congrArg Subtype.val heq)
            change Sym2.map Prod.swap (Sym2.map Prod.swap s(u₁, v₁)) =
              Sym2.map Prod.swap (Sym2.map Prod.swap s(u₂, v₂)) at h2
            have hswap_id : (Prod.swap ∘ Prod.swap : Box L → Box L) = id := funext fun _ ↦ rfl
            rw [Sym2.map_map, Sym2.map_map, hswap_id, Sym2.map_id] at h2
            exact h2
    have h := h_horiz_gen S'
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    have hS'_rows : (S'.image fun z ↦ z.2) = cols := by
      dsimp only [S', cols]; rw [Finset.image_image]; rfl
    rw [hS'_card, hS'_rows] at h; omega
  have hprod : S.card ≤ cols.card * rows.card :=
    (Finset.card_le_card fun z hz ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩).trans_eq
      (Finset.card_product _ _)
  have hcols_le : cols.card ≤ S.card := Finset.card_image_le
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hB0 : B S = ∅ := Finset.eq_empty_of_forall_notMem fun b hb ↦ by
      rcases b with ⟨e, _⟩; induction e using Sym2.ind with
      | _ u _ =>
        have := Finset.card_pos.mpr ⟨u, (Finset.mem_filter.mp hb).2 u (Sym2.mem_mk_left _ _)⟩
        omega
    rw [hB0]; exact Nat.zero_le _
  · have hpr : 1 ≤ rows.card := Finset.card_pos.mpr ((Finset.card_pos.mp hpos).image _)
    have hpc : 1 ≤ cols.card := Finset.card_pos.mpr ((Finset.card_pos.mp hpos).image _)
    rw [hB_split]
    exact card_bondsIn_arith h_horiz h_vert hprod hcols_le hpr hpc
private theorem applyBond_box_swap_apply {L : ℕ} (η : Config L) {x y : Box L}
    (hxy : manhattanDist x y = 1) (hx : η x = true) (hy : η y = false) (z : Box L) :
    applyBond (.box x y hxy) η z = if z = y then true else if z = x then false else η z := by
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all

private theorem exists_step_left_isolated {U Δ : ℝ} {L : ℕ} (y : Fin (L + 1))
    (hy : 1 ≤ y.val ∧ y.val < L) (x₀ : ℕ) (hx0 : 1 ≤ x₀) (hx0L : x₀ < L)
    (η : Config L) (hp_occ : η (⟨x₀, by omega⟩, y) = true)
    (hq_f : η (⟨x₀ - 1, by omega⟩, y) = false)
    (hq_no_nb : ∀ z ∈ interiorBox L, z ≠ (⟨x₀, by omega⟩, y) →
      manhattanDist (⟨x₀ - 1, by omega⟩, y) z = 1 → η z = false) :
    let p : Box L := (⟨x₀, by omega⟩, y)
    let q : Box L := (⟨x₀ - 1, by omega⟩, y)
    ∃ η₁ : Config L, KawasakiStep η η₁ ∧
      hamiltonian U Δ η₁ =
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η p).card : ℝ) ∧
      η₁ q = true ∧ (interiorOccupiedNeighbors L η₁ q).card = 0 ∧
      ∀ z : Box L, η₁ z = if z = q then true else if z = p then false else η z := by
  let p : Box L := (⟨x₀, by omega⟩, y)
  let q : Box L := (⟨x₀ - 1, by omega⟩, y)
  have hp_int : p ∈ interiorBox L := by simp [mem_interiorBox, p, hy]; omega
  have hadj : manhattanDist p q = 1 := by simp [manhattanDist_apply, p, q]; omega
  have hne : q ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, q, p]; omega
  let b := OrientedBond.box p q hadj
  let η₀ := Function.update η p false
  have hq_f0 : η₀ q = false := by simp only [η₀, Function.update_of_ne hne]; exact hq_f
  have hupd_f : applyBond b η = Function.update η₀ q true := funext fun z ↦ by
    rw [applyBond_box_swap_apply η hadj hp_occ hq_f]
    by_cases h1 : z = q
    · rw [h1]; simp [η₀]
    · by_cases h2 : z = p <;> simp [η₀, h1, h2, hne.symm]
  have hupd := applyBond_box_swap_apply η hadj hp_occ hq_f
  have hH1 : hamiltonian U Δ η₀ =
      hamiltonian U Δ η - Δ + U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by
    simpa [η₀] using hamiltonian_update_interior_false U Δ η hp_int hp_occ
  have hH2 : hamiltonian U Δ (applyBond b η) =
      hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by
    by_cases hq_bd : q ∈ interiorBoundary L
    · rw [hupd_f, hamiltonian_update_boundary_true U Δ η₀ hq_bd hq_f0, hH1]; ring
    · have hq_int : q ∈ interiorBox L := by
        rw [interiorBox_eq_sdiff]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq_bd⟩
      have hnb_q : (interiorOccupiedNeighbors L η₀ q).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz; simp only [mem_interiorOccupiedNeighbors] at hz
        by_cases h2 : z = p
        · rw [h2] at hz; simp [η₀] at hz
        · have := hq_no_nb z hz.1 h2 hz.2.1; simp [η₀, h2, this] at hz
      rw [hupd_f, hamiltonian_update_interior_true U Δ η₀ hq_int hq_f0, hH1, hnb_q]; ring
  have hq_iso : (interiorOccupiedNeighbors L (applyBond b η) q).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz; simp only [mem_interiorOccupiedNeighbors, b, hupd] at hz
    split_ifs at hz with h1 h2
    · rw [h1] at hz; simp [manhattanDist] at hz
    · simp at hz
    · have := hq_no_nb z hz.1 h2 hz.2.1; simp [this] at hz
  exact ⟨applyBond b η, ⟨b, rfl⟩, hH2, by rw [hupd]; simp [q], hq_iso, hupd⟩

private theorem exists_peel_left_to_exit {U Δ : ℝ} (hU : 0 < U) (hΔ : 0 < Δ)
    {L : ℕ} (y : Fin (L + 1)) (hy : 1 ≤ y.val ∧ y.val < L)
    (x₀ : ℕ) (hx0L : x₀ < L)
    (η : Config L) (hp_occ : η (⟨x₀, by omega⟩, y) = true)
    (h_left_empty : ∀ j : ℕ, ∀ hj : j < x₀, η (⟨j, by omega⟩, y) = false)
    (h_left_no_nb : ∀ j : ℕ, ∀ hj : j < x₀,
      ∀ z ∈ interiorBox L, z ≠ (⟨x₀, by omega⟩, y) → manhattanDist (⟨j, by omega⟩, y) z = 1 →
        η z = false) :
    ∃ η' : Config L, ∃ ω : KawasakiPath η η',
      hamiltonian U Δ η' ≤
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η (⟨x₀, by omega⟩, y)).card : ℝ) - Δ ∧
      pathMaxEnergy U Δ ω ≤
        hamiltonian U Δ η + U * ((interiorOccupiedNeighbors L η (⟨x₀, by omega⟩, y)).card : ℝ) ∧
      η' = fun z ↦ if z = (⟨x₀, by omega⟩, y) then false else η z := by
  induction x₀ generalizing η with
  | zero =>
      let p : Box L := (⟨0, by omega⟩, y)
      let b := OrientedBond.exit p ⟨1, by decide⟩ (Or.inl (by simp [stepZ2, p]))
      have hupd_ite : ∀ z : Box L, applyBond b η z = if z = p then false else η z :=
        fun _ ↦ by rfl
      have hupd : applyBond b η = Function.update η p false :=
        funext fun z ↦ by simp only [hupd_ite, Function.update_apply]
      have hH : hamiltonian U Δ (applyBond b η) = hamiltonian U Δ η - Δ := by
        rw [hupd]; exact hamiltonian_update_boundary_false U Δ η (by simp [p]) hp_occ
      have hnonneg : (0 : ℝ) ≤ U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by positivity
      dsimp only [p] at hnonneg
      refine ⟨applyBond b η, .cons ⟨b, rfl⟩ (.nil _), by linarith, ?_, funext hupd_ite⟩
      change max (hamiltonian U Δ η) (hamiltonian U Δ (applyBond b η)) ≤ _
      rw [hH]; exact max_le (by linarith) (by linarith)
  | succ k ih =>
      let p : Box L := (⟨k + 1, by omega⟩, y)
      let q : Box L := (⟨k, by omega⟩, y)
      have hne : q ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, q, p]
      obtain ⟨η₁, hstep, hH1, hq_occ, hq_iso, hupd⟩ :=
        exists_step_left_isolated (U := U) (Δ := Δ) y hy (k + 1) (by omega) hx0L η hp_occ
          (h_left_empty k (by omega)) (h_left_no_nb k (by omega))
      simp only [Nat.add_sub_cancel] at hq_occ hq_iso hupd
      obtain ⟨η', ω', hH', hmax', hη'_eq⟩ := ih (by omega) η₁ hq_occ
        (fun j hj ↦ by
          have hjq : (⟨j, by omega⟩, y) ≠ q := by simp [Prod.ext_iff, Fin.ext_iff, q]; omega
          have hjp : (⟨j, by omega⟩, y) ≠ p := by simp [Prod.ext_iff, Fin.ext_iff, p]; omega
          rw [hupd, ite_eq_right hjq, ite_eq_right hjp]; exact h_left_empty j (by omega))
        (fun j hj z hz hzq hd ↦ by
          rw [hupd]; split_ifs with h1 h2
          · exact False.elim (hzq h1)
          · rfl
          · exact h_left_no_nb j (by omega) z hz h2 hd)
      rw [hq_iso] at hH' hmax'; simp only [Nat.cast_zero, mul_zero, add_zero] at hH' hmax'
      have hnonneg : (0 : ℝ) ≤ U * ((interiorOccupiedNeighbors L η p).card : ℝ) := by positivity
      dsimp only [p] at hnonneg
      refine ⟨η', .cons hstep ω', by linarith, ?_, ?_⟩
      · simp only [pathMaxEnergy_cons]; exact max_le (by linarith) (by linarith)
      · funext z; change η' z = if z = p then false else η z
        rw [hη'_eq]; dsimp only
        by_cases h1 : z = q
        · rw [ite_eq_left h1, h1, ite_eq_right hne]
          exact (h_left_empty k (by omega)).symm
        · rw [ite_eq_right h1, hupd, ite_eq_right h1]

private theorem mem_interiorBoundary_of_outsideBox {L : ℕ} {x : Box L} {d : Fin 4}
    (hd : outsideBox L (stepZ2 x d)) : x ∈ interiorBoundary L := by
  rw [mem_interiorBoundary]
  have hx1 := Nat.lt_succ_iff.mp x.1.isLt; have hx2 := Nat.lt_succ_iff.mp x.2.isLt
  fin_cases d <;> dsimp only [outsideBox, stepZ2] at hd <;> omega

/-- Any configuration supported on an interior $2 \times 2$ square $[x_0, x_0 + 1] \times
[y_0, y_0 + 1] \subseteq \Lambda_0$ is robust for $L \ge 3$, $U > 0$, and
$\frac{3}{2}U < \Delta < 2U$. -/
theorem isRobust_of_interior_two_by_two
    {L : ℕ} {U Δ : ℝ} (hU : 0 < U)
    (hΔ_low : (3 / 2) * U < Δ) (hΔ_high : Δ < 2 * U)
    {η : Config L} {x₀ y₀ : ℕ} (hx0 : 1 ≤ x₀) (hx1 : x₀ + 1 < L)
    (hy0 : 1 ≤ y₀) (hy1 : y₀ + 1 < L)
    (hrect : ∀ z : Box L, η z = true ↔
      (x₀ ≤ z.1.val ∧ z.1.val ≤ x₀ + 1 ∧ y₀ ≤ z.2.val ∧ z.2.val ≤ y₀ + 1)) :
    IsRobust U Δ η := by
  have hΔ_pos : 0 < Δ := by linarith
  have huniq := hasUniqueCluster_of_rect (by omega) (by omega) (by omega) (by omega) hrect
  have hside := circumscribingMinSide_of_rect (by omega) (by omega) (by omega) (by omega) hrect
  have hside2 : circumscribingMinSide L η = 2 := by rw [hside]; omega
  let p00 : Box L := (⟨x₀, by omega⟩, ⟨y₀, by omega⟩)
  let p10 : Box L := (⟨x₀ + 1, by omega⟩, ⟨y₀, by omega⟩)
  let p01 : Box L := (⟨x₀, by omega⟩, ⟨y₀ + 1, by omega⟩)
  let p11 : Box L := (⟨x₀ + 1, by omega⟩, ⟨y₀ + 1, by omega⟩)
  refine ⟨huniq, Or.inr ⟨le_antisymm ?_ ?_, hside2⟩⟩
  · have hnb_p00 : (interiorOccupiedNeighbors L η p00).card = 2 := by
      have heq : interiorOccupiedNeighbors L η p00 = {p10, p01} := by
        ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, hrect,
          manhattanDist_apply, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
          p00, p10, p01]; omega
      rw [heq, Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff, p10, p01])]
    obtain ⟨η₂, ω₂, hH₂, hmax₂, hη₂_eq⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨y₀, by omega⟩
      (by simp; omega) x₀ (by omega) η ((hrect p00).mpr (by simp [p00]))
      (fun j hj ↦ by rw [Bool.eq_false_iff, ne_eq, hrect]; simp; omega)
      (fun j hj z hz hzp0 hd ↦ by
        rw [Bool.eq_false_iff, ne_eq, hrect]; rw [ne_eq] at hzp0
        simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff] at hzp0 hd ⊢; omega)
    have hη₂_char : ∀ z : Box L, η₂ z = true ↔ (z = p10 ∨ z = p01 ∨ z = p11) := by
      intro z; rw [hη₂_eq]; dsimp only
      by_cases hzp0 : z = p00
      · rw [hzp0]; simp [Prod.ext_iff, Fin.ext_iff, p00, p10, p01, p11]
      · rw [ite_eq_right hzp0]; simp only [Prod.ext_iff, Fin.ext_iff, p00] at hzp0
        simp only [hrect, Prod.ext_iff, Fin.ext_iff, p10, p01, p11]; omega
    have hnb_p01 : (interiorOccupiedNeighbors L η₂ p01).card = 1 := by
      have heq : interiorOccupiedNeighbors L η₂ p01 = {p11} := by
        ext z; simp only [mem_interiorOccupiedNeighbors, mem_interiorBox, hη₂_char,
          manhattanDist_apply, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
          p01, p10, p11]; omega
      rw [heq, Finset.card_singleton]
    obtain ⟨η₄, ω₄, hH₄, hmax₄, _⟩ := exists_peel_left_to_exit hU hΔ_pos ⟨y₀ + 1, by omega⟩
      (by simp; omega) x₀ (by omega) η₂ ((hη₂_char p01).mpr (Or.inr (Or.inl rfl)))
      (fun j hj ↦ by
        rw [Bool.eq_false_iff, ne_eq, hη₂_char]; simp [Prod.ext_iff, Fin.ext_iff, p10, p01, p11]
        omega)
      (fun j hj z hz hzp1 hd ↦ by
        rw [Bool.eq_false_iff, ne_eq, hη₂_char]; rw [ne_eq] at hzp1
        simp only [manhattanDist_apply, Prod.ext_iff, Fin.ext_iff, p10, p01, p11] at hzp1 hd ⊢
        omega)
    rw [hnb_p00] at hH₂ hmax₂; rw [hnb_p01] at hH₄ hmax₄
    norm_num at hH₂ hmax₂ hH₄ hmax₄
    have hη₄_low : η₄ ∈ lowerEnergySet U Δ η := mem_lowerEnergySet.mpr (by linarith)
    have hmax_full : pathMaxEnergy U Δ (ω₂.append ω₄) ≤ hamiltonian U Δ η + 2 * U := by
      rw [pathMaxEnergy_append]; exact max_le (by linarith) (by linarith)
    exact le_trans (stabilityLevel_le_of_path hη₄_low (ω₂.append ω₄))
      (WithTop.coe_le_coe.mpr (by linarith))
  · rw [le_stabilityLevel_iff]
    intro η' hη' ω; rw [mem_lowerEnergySet] at hη'
    have hcard_η : (occupiedSites L η).card = 4 := by
      let xs : Finset (Fin (L + 1)) := {⟨x₀, by omega⟩, ⟨x₀ + 1, by omega⟩}
      let ys : Finset (Fin (L + 1)) := {⟨y₀, by omega⟩, ⟨y₀ + 1, by omega⟩}
      have heq : occupiedSites L η = xs ×ˢ ys := by
        ext z; simp only [mem_occupiedSites, hrect, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, xs, ys]; omega
      rw [heq, Finset.card_product, Finset.card_pair (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp [Fin.ext_iff])]
    have hbonds_η : (occupiedBonds L η).card = 4 := by
      let bA : InteriorBond L := ⟨s(p00, p10), by simp [p00, p10, manhattanDist_apply]; omega⟩
      let bB : InteriorBond L := ⟨s(p01, p11), by simp [p01, p11, manhattanDist_apply]; omega⟩
      let bC : InteriorBond L := ⟨s(p00, p01), by simp [p00, p01, manhattanDist_apply]; omega⟩
      let bD : InteriorBond L := ⟨s(p10, p11), by simp [p10, p11, manhattanDist_apply]; omega⟩
      let f : ∀ i < 4, InteriorBond L :=
        fun i _ ↦ match i with | 0 => bA | 1 => bB | 2 => bC | _ => bD
      have hcases : ∀ {k : ℕ}, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun hk ↦ by omega
      refine Finset.card_eq_of_bijective f (fun b hb ↦ ?_) (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
      · rcases b with ⟨e, he_bond⟩; induction e using Sym2.ind with
        | _ u v =>
          have hd := ((isInteriorBond_mk u v).mp he_bond).2.2; simp only [manhattanDist_apply] at hd
          have hu := (hrect u).mp (mem_occupiedBonds.mp hb u (Sym2.mem_mk_left _ _))
          have hv := (hrect v).mp (mem_occupiedBonds.mp hb v (Sym2.mem_mk_right _ _))
          have mk1 {a b : Box L} {ha : IsInteriorBond L s(a, b)} (h1 : a = u) (h2 : b = v) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            Subtype.ext (by dsimp only; rw [h1, h2])
          have mk2 {a b : Box L} {ha : IsInteriorBond L s(a, b)} (h1 : a = v) (h2 : b = u) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            Subtype.ext (by dsimp only; rw [h1, h2]; exact Sym2.eq_swap)
          have mkEq {a b : Box L} {ha : IsInteriorBond L s(a, b)}
              (ha1 : a.1.val = u.1.val) (ha2 : a.2.val = u.2.val)
              (hb1 : b.1.val = v.1.val) (hb2 : b.2.val = v.2.val) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            mk1 (Prod.ext (Fin.ext ha1) (Fin.ext ha2)) (Prod.ext (Fin.ext hb1) (Fin.ext hb2))
          have mkEqSwap {a b : Box L} {ha : IsInteriorBond L s(a, b)}
              (ha1 : a.1.val = v.1.val) (ha2 : a.2.val = v.2.val)
              (hb1 : b.1.val = u.1.val) (hb2 : b.2.val = u.2.val) :
              (⟨s(a, b), ha⟩ : InteriorBond L) = ⟨s(u, v), he_bond⟩ :=
            mk2 (Prod.ext (Fin.ext ha1) (Fin.ext ha2)) (Prod.ext (Fin.ext hb1) (Fin.ext hb2))
          by_cases hy_eq : u.2.val = v.2.val
          · rcases (by omega : u.2.val = y₀ ∨ u.2.val = y₀ + 1) with hy2 | hy2 <;>
              rcases (by omega : (u.1.val = x₀ ∧ v.1.val = x₀ + 1) ∨
                (u.1.val = x₀ + 1 ∧ v.1.val = x₀)) with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
            · exact ⟨0, by omega, mkEq (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)⟩
            · exact ⟨0, by omega, mkEqSwap (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)⟩
            · exact ⟨1, by omega, mkEq (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
            · exact ⟨1, by omega, mkEqSwap (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
          · have hx_eq : u.1.val = v.1.val := by omega
            rcases (by omega : u.1.val = x₀ ∨ u.1.val = x₀ + 1) with hu1 | hu1 <;>
              rcases (by omega : (u.2.val = y₀ ∧ v.2.val = y₀ + 1) ∨
                (u.2.val = y₀ + 1 ∧ v.2.val = y₀)) with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact ⟨2, by omega, mkEq (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)⟩
            · exact ⟨2, by omega, mkEqSwap (by dsimp only [p00]; omega) (by dsimp only [p00]; omega)
                (by dsimp only [p01]; omega) (by dsimp only [p01]; omega)⟩
            · exact ⟨3, by omega, mkEq (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
            · exact ⟨3, by omega, mkEqSwap (by dsimp only [p10]; omega) (by dsimp only [p10]; omega)
                (by dsimp only [p11]; omega) (by dsimp only [p11]; omega)⟩
      · rcases hcases hi with rfl | rfl | rfl | rfl <;>
          simp only [f, bA, bB, bC, bD, mem_occupiedBonds, Sym2.mem_iff] <;>
          rintro z (rfl | rfl) <;> rw [hrect] <;> simp [p00, p10, p01, p11]
      · rcases hcases hi with rfl | rfl | rfl | rfl <;>
          rcases hcases hj with rfl | rfl | rfl | rfl <;> first | rfl |
          (have hval := congrArg Subtype.val hij; dsimp only [f, bA, bB, bC, bD] at hval
           simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff, p00, p10, p01, p11] at hval; omega)
    have hH_η : hamiltonian U Δ η = 4 * Δ - 4 * U := by
      rw [hamiltonian_def]; dsimp only; rw [hcard_η, hbonds_η]; norm_num; ring
    let cap : ℕ → ℕ := fun m ↦
      if m ≤ 1 then 0 else if m = 2 then 1 else if m = 3 then 2 else if m = 4 then 4 else 5
    have h_energy_lb : ∀ ζ : Config L, ∀ m : ℕ,
        ((interiorBox L).filter fun x ↦ ζ x = true).card ≤ m → m ≤ 5 →
        Δ * ((occupiedSites L ζ).card : ℝ) - U * (cap m : ℝ) ≤ hamiltonian U Δ ζ := by
      intro ζ m hm hm5
      have hb_eq : occupiedBonds L ζ = Finset.univ.filter fun b : InteriorBond L ↦
          ∀ x ∈ b.1, x ∈ (interiorBox L).filter fun z ↦ ζ z = true := by
        ext ⟨e, he⟩; induction e using Sym2.ind with
        | _ u v =>
          rw [isInteriorBond_mk] at he
          simp only [mem_occupiedBonds, Sym2.mem_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h z hz ↦ ⟨?_, h z hz⟩, fun h z hz ↦ (h z hz).2⟩
          rcases hz with rfl | rfl <;> tauto
      have hble := card_bondsIn_le ((interiorBox L).filter fun z ↦ ζ z = true)
      rw [← hb_eq] at hble
      have hcap : (occupiedBonds L ζ).card ≤ cap m := by
        dsimp only [cap]; split_ifs at hble ⊢ <;> omega
      have hcap_r : ((occupiedBonds L ζ).card : ℝ) ≤ (cap m : ℝ) := by exact_mod_cast hcap
      rw [hamiltonian_def]; dsimp only; nlinarith
    have hnot_345 : ¬ (3 ≤ (occupiedSites L η').card ∧ (occupiedSites L η').card ≤ 5) := by
      rintro ⟨h3, h5⟩
      have hlb := h_energy_lb η' (occupiedSites L η').card
        (Finset.card_le_card fun z hz ↦ mem_occupiedSites.mpr (Finset.mem_filter.mp hz).2) h5
      rw [hH_η] at hη'
      rcases (by omega : (occupiedSites L η').card = 3 ∨ (occupiedSites L η').card = 4 ∨
        (occupiedSites L η').card = 5) with hc | hc | hc <;>
        (rw [hc] at hlb; dsimp only [cap] at hlb; norm_num at hlb
         linarith only [hΔ_low, hΔ_high, hU, hη', hlb])
    have hnot_int_of_bd : ∀ (x : Box L) (ζ : Config L),
        x ∈ interiorBoundary L → x ∉ (interiorBox L).filter fun z ↦ ζ z = true :=
      fun x ζ hbd hm ↦ by
        have h1' := (Finset.mem_filter.mp hm).1
        rw [interiorBox_eq_sdiff] at h1'; exact (Finset.mem_sdiff.mp h1').2 hbd
    have hexit_45 : ∀ {ζ₁ ζ₂ : Config L} (ω' : KawasakiPath ζ₁ ζ₂),
        (4 ≤ (occupiedSites L ζ₁).card ∧ (occupiedSites L ζ₁).card ≤ 5) →
        ¬ (4 ≤ (occupiedSites L ζ₂).card ∧ (occupiedSites L ζ₂).card ≤ 5) →
        2 * U + (4 * Δ - 4 * U) ≤ pathMaxEnergy U Δ ω' := by
      intro ζ₁ ζ₂ ω' h1 h2
      induction ω' with
      | nil _ => exact False.elim (h2 h1)
      | @cons α β γ hstep ω_tail ih =>
          by_cases hβ : 4 ≤ (occupiedSites L β).card ∧ (occupiedSites L β).card ≤ 5
          · exact le_trans (ih hβ h2) (le_max_right _ _)
          · rcases hstep with ⟨b, rfl⟩; cases b with
            | box x y hxy =>
                by_cases hxy_eq : α x = α y
                · have heq : applyBond (.box x y hxy) α = α := funext fun z ↦ by
                    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all
                  rw [heq] at hβ; exact False.elim (hβ h1)
                · cases hx : α x <;> cases hy : α y <;> simp [hx, hy] at hxy_eq
                  · have hxy' : manhattanDist y x = 1 := by rw [manhattanDist_symm]; exact hxy
                    have heq : applyBond (.box x y hxy) α = applyBond (.box y x hxy') α := by
                      have hne : x ≠ y := by intro h; subst h; simp [manhattanDist] at hxy
                      funext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;>
                        simp [hzx, hzy, hne, hne.symm]
                    rw [heq] at hβ; have := swap_occupiedSites_card α hxy' hy hx; omega
                  · have := swap_occupiedSites_card α hxy hx hy; omega
            | exit x d hd =>
                refine le_trans ?_ (le_max_left _ _)
                by_cases hx : α x = true
                · have hupd_e : applyBond (.exit x d hd) α = Function.update α x false :=
                    funext fun z ↦ by rw [applyBond_exit_apply]; by_cases hzx : z = x <;> simp [hzx]
                  have hcard_er : (occupiedSites L (applyBond (.exit x d hd) α)).card =
                      (occupiedSites L α).card - 1 := by
                    rw [hupd_e, occupiedSites_update_false,
                      Finset.card_erase_of_mem (mem_occupiedSites.mpr hx)]
                  have hα4 : (occupiedSites L α).card = 4 := by omega
                  have hx_nint := hnot_int_of_bd x α (mem_interiorBoundary_of_outsideBox hd)
                  have hint_le3 : ((interiorBox L).filter fun z ↦ α z = true).card ≤ 3 :=
                    (Finset.card_le_card fun z hz ↦ Finset.mem_erase.mpr
                      ⟨fun h ↦ by rw [h] at hz; exact hx_nint hz,
                       mem_occupiedSites.mpr (Finset.mem_filter.mp hz).2⟩
                    ).trans_eq (by rw [Finset.card_erase_of_mem (mem_occupiedSites.mpr hx), hα4])
                  have hlb := h_energy_lb α 3 hint_le3 (by omega)
                  have hα4_r : ((occupiedSites L α).card : ℝ) = 4 := by rw [hα4]; norm_num
                  rw [hα4_r] at hlb; dsimp only [cap] at hlb; norm_num at hlb
                  linarith only [hΔ_low, hΔ_high, hU, hlb]
                · have heq : applyBond (.exit x d hd) α = α := funext fun z ↦ by
                    rw [applyBond_exit_apply]; by_cases hzx : z = x
                    · rw [ite_eq_left hzx, hzx]
                      exact match hval : α x with | false => rfl | true => False.elim (hx hval)
                    · rw [ite_eq_right hzx]
                  rw [heq] at hβ; exact False.elim (hβ h1)
            | entry y d hd =>
                refine le_trans ?_ (le_max_right _ _)
                by_cases hy : α y = true
                · have heq : applyBond (.entry y d hd) α = α := funext fun z ↦ by
                    rw [applyBond_entry_apply]; by_cases hzy : z = y
                    · rw [ite_eq_left hzy, hzy, hy]
                    · rw [ite_eq_right hzy]
                  rw [heq] at hβ; exact False.elim (hβ h1)
                · have hyf : α y = false :=
                    match hval : α y with | false => rfl | true => False.elim (hy hval)
                  have hupd_i : applyBond (.entry y d hd) α = Function.update α y true :=
                    funext fun z ↦ by
                      rw [applyBond_entry_apply]; by_cases hzy : z = y <;> simp [hzy]
                  have hcard_ins : (occupiedSites L (applyBond (.entry y d hd) α)).card =
                      (occupiedSites L α).card + 1 := by
                    rw [hupd_i, occupiedSites_update_true α hyf,
                      Finset.card_insert_of_notMem (by rw [mem_occupiedSites]; exact hy)]
                  have hα5 : (occupiedSites L α).card = 5 := by omega
                  have hy_nint := hnot_int_of_bd y (applyBond (.entry y d hd) α)
                    (mem_interiorBoundary_of_outsideBox hd)
                  have hint_le5 : ((interiorBox L).filter fun z ↦
                      applyBond (.entry y d hd) α z = true).card ≤ 5 :=
                    (Finset.card_le_card fun z hz ↦ by
                      have hzy : z ≠ y := fun h ↦ by rw [h] at hz; exact hy_nint hz
                      have hz_occ := (Finset.mem_filter.mp hz).2
                      rw [applyBond_entry_apply, ite_eq_right hzy] at hz_occ
                      exact mem_occupiedSites.mpr hz_occ).trans_eq hα5
                  have hlb := h_energy_lb (applyBond (.entry y d hd) α) 5 hint_le5 (by omega)
                  have hcard6 : (occupiedSites L (applyBond (.entry y d hd) α)).card = 6 := by omega
                  have hcard6_r : ((occupiedSites L (applyBond (.entry y d hd) α)).card : ℝ) = 6 :=
                    by rw [hcard6]; norm_num
                  rw [hcard6_r] at hlb; dsimp only [cap] at hlb; norm_num at hlb
                  have hstep_le : hamiltonian U Δ (applyBond (.entry y d hd) α) ≤
                      pathMaxEnergy U Δ ω_tail := hamiltonian_left_le_pathMaxEnergy U Δ ω_tail
                  linarith only [hΔ_low, hΔ_high, hU, hlb, hstep_le]
    rw [hH_η]; exact hexit_45 ω (by omega) (by omega)

/-! ## 8. Microscopic MDP Action Space and Reward Functions -/

/-- Microscopic control actions $a \in A(\eta)$: either do nothing ($a = 0$) or interchange
particles along an oriented nearest-neighbor bond $b = (x \to y) \in \Lambda^{*, \mathrm{orie}}$. -/
inductive MicroAction (L : ℕ) : Type
  | stay : MicroAction L
  | swap (x y : Box L) (h : manhattanDist x y = 1) : MicroAction L
  deriving DecidableEq
/-- The post-decision configuration $\eta^a$ obtained immediately after applying $a$ to $\eta$. -/
def postDecisionConfig {L : ℕ} (a : MicroAction L) (η : Config L) : Config L :=
  match a with | .stay => η | .swap x y h => applyBond (.box x y h) η
@[simp] theorem postDecisionConfig_stay {L : ℕ} (η : Config L) :
    postDecisionConfig (.stay : MicroAction L) η = η := by rfl
@[simp] theorem postDecisionConfig_swap {L : ℕ} (x y : Box L) (h : manhattanDist x y = 1)
    (η : Config L) : postDecisionConfig (.swap x y h) η = applyBond (.box x y h) η := by rfl
/-- Predicate asserting that $\eta$ is constant across all sites in $\Lambda$. -/
@[expose] def isUniformConfig {L : ℕ} (η : Config L) : Prop := ∀ x y : Box L, η x = η y
noncomputable instance instFintypeMicroAction (L : ℕ) : Fintype (MicroAction L) :=
  Fintype.ofEquiv (Unit ⊕ {p : Box L × Box L // manhattanDist p.1 p.2 = 1})
    { toFun := fun | Sum.inl () => .stay | Sum.inr ⟨(x, y), h⟩ => .swap x y h
      invFun := fun | .stay => Sum.inl () | .swap x y h => Sum.inr ⟨(x, y), h⟩
      left_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨⟨x, y⟩, h⟩ <;> rfl
      right_inv := fun a ↦ by cases a <;> rfl }
/-- The microscopic action space $A(\eta)$ of admissible actions at configuration $\eta$. -/
noncomputable def microActionSpace (L : ℕ) (η : Config L) : Finset (MicroAction L) := by
  classical
  exact if isUniformConfig η then {.stay}
  else Finset.univ.filter fun a ↦ match a with | .stay => False | .swap x y _ => η x ≠ η y
theorem microActionSpace_nonempty {L : ℕ} (η : Config L) : (microActionSpace L η).Nonempty := by
  classical
  unfold microActionSpace; split_ifs with hunif
  · exact ⟨.stay, Finset.mem_singleton_self _⟩
  · unfold isUniformConfig at hunif; push Not at hunif; obtain ⟨x, y, hne⟩ := hunif
    have hstep : ∀ d : ℕ, ∀ u v : Box L, manhattanDist u v = d → η u ≠ η v →
        ∃ a b : Box L, manhattanDist a b = 1 ∧ η a ≠ η b := by
      intro d; induction d with
      | zero =>
          intro u v h0 huv; rw [manhattanDist_eq_zero_iff] at h0; exact False.elim (huv (h0 ▸ rfl))
      | succ d ihd =>
          intro u v hd huv
          have go (u' : Box L) (h1 : manhattanDist u u' = 1) (hd' : manhattanDist u' v = d) :
              ∃ a b : Box L, manhattanDist a b = 1 ∧ η a ≠ η b :=
            if heq : η u = η u' then ihd u' v hd' (heq ▸ huv) else ⟨u, u', h1, heq⟩
          by_cases h1 : u.1.val = v.1.val
          · by_cases hlt : u.2.val < v.2.val
            · exact go (u.1, ⟨u.2.val + 1, by omega⟩) (by simp [manhattanDist_apply])
                (by simp only [manhattanDist_apply] at hd ⊢; omega)
            · refine go (u.1, ⟨u.2.val - 1, by omega⟩) ?_ ?_ <;>
                (simp only [manhattanDist_apply, h1] at hd ⊢; omega)
          · by_cases hlt : u.1.val < v.1.val
            · exact go (⟨u.1.val + 1, by omega⟩, u.2) (by simp [manhattanDist_apply])
                (by simp only [manhattanDist_apply] at hd ⊢; omega)
            · refine go (⟨u.1.val - 1, by omega⟩, u.2) ?_ ?_ <;>
                (simp only [manhattanDist_apply] at hd ⊢; omega)
    obtain ⟨a, b, hab, hne_ab⟩ := hstep (manhattanDist x y) x y rfl hne
    exact ⟨.swap a b hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ab⟩⟩
/-- First microscopic reward function $r_1(\eta, a) = \mathbf{1}_{\{\eta = \eta^*\}}$. -/
def microReward1 {L : ℕ} (η : Config L) (_a : MicroAction L) : ℝ :=
  if η = fullConfig L then 1 else 0
theorem microReward1_def {L : ℕ} :
    @microReward1 L = fun η _a ↦ if η = fullConfig L then 1 else 0 := by rfl
@[simp] theorem microReward1_apply {L : ℕ} (η : Config L) (a : MicroAction L) :
    microReward1 η a = if η = fullConfig L then 1 else 0 := by rfl
/-- Second microscopic reward function $r_2(\eta, a) = -[H(\eta^a) - H(\eta)]$. -/
def microReward2 (U Δ : ℝ) {L : ℕ} (η : Config L) (a : MicroAction L) : ℝ :=
  -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η)
theorem microReward2_def (U Δ : ℝ) {L : ℕ} :
    @microReward2 U Δ L = fun η a ↦
      -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η) := by rfl
@[simp] theorem microReward2_apply (U Δ : ℝ) {L : ℕ} (η : Config L) (a : MicroAction L) :
    microReward2 U Δ η a = -(hamiltonian U Δ (postDecisionConfig a η) - hamiltonian U Δ η) := by rfl
theorem microReward2_stay (U Δ : ℝ) {L : ℕ} (η : Config L) :
    microReward2 U Δ η (.stay : MicroAction L) = 0 := by simp
end
end Papers.arxiv_2603_18903
