module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_29520.TASEPGenerator
public import Papers.arxiv_2605_29520.ShiftedStripDiagrams
/-!
# TASEP State Walks, Standard Young Tableaux, and Particle-Hole Symmetry
Covering bijection `youngDigraph (N + 1) → tasepDigraph N`, walk-to-SYT bijection, walk
enumeration, shifted-shape closed walks, two-site witnesses, and particle-hole duality.
## Main declarations
- `StripDiagram`, `stripConfig`, `stripConfigHom`, `youngStepEquiv`, `youngArrowWalkEquivTASEP`
- `youngArrowWalk_length_eq`, `youngArrowWalkEquivSYT`, `walkCount_eq_sytCount`,
  `errata_walkCount_zero_ne_sytCount`
- `zigzagOfOutline`, `sdiff_eq_translateDiagram_shiftedShape`,
  `closedWalkCount_eq_sytCount_shiftedShape`, `closedWalkCount_zero_eq_sytCount_shiftedStrip`
- `fig2D1`, `fig2D2`, `fig2_walkCount_eq_sytCount`, `closedWalk2_walkCount_eq_sytCount`
- `particleHoleConfig`, `greedyOutlineList_swapDiagram`, `isTASEPStep_particleHoleConfig`,
  `walkCount_particleHoleConfig`, `sytCount_swapDiagram_sdiff`
## Source correspondence & errata
- `main.tex` (`arXiv:2605.29520v1`, Sec. 3.1, ll. 470--644).
- `1 ≤ N` is required (`errata_walkCount_zero_ne_sytCount`); 7-step Fig. 2 goes `(0, 1) → (0, 0)`.
- Fig. 2 Panel a) swaps labels `4, 5`; Cartesian `(x, y) ↦ (-y, -x)` maps to `swapDiagram`.
-/
public section
namespace Papers.arxiv_2605_29520
open Finset Function TauCeti
/-- Strip diagram subtype `{D : Diagram // IsStripDiagram (N + 1) D}` of width `N + 1`. -/
abbrev StripDiagram (N : ℕ) : Type := {D : Diagram // IsStripDiagram (N + 1) D}
/-! ### 1. Map `f = g ∘ h` and covering bijection `youngDigraph → tasepDigraph` -/
/-- Open-TASEP configuration $f(D) = g(h(D))$ encoded by a strip diagram `D`. -/
@[expose] def stripConfig {N : ℕ} {D : Diagram} (hD : IsStripDiagram (N + 1) D) : Config N :=
  outlineToConfig N (diagramOutline hD)
lemma stripConfig_def {N : ℕ} {D : Diagram} (hD : IsStripDiagram (N + 1) D) :
    stripConfig hD = outlineToConfig N (diagramOutline hD) := rfl
@[simp] theorem stripConfig_apply_val {N : ℕ} {D : Diagram} (hD : IsStripDiagram (N + 1) D)
    (i : Fin N) : (stripConfig hD i).val =
      diagHeight (N + 1) D i.castSucc - diagHeight (N + 1) D i.succ :=
  outlineToConfig_diagramOutline_val hD i
theorem stripConfig_eq_iff {N : ℕ} {D : Diagram} (hD : IsStripDiagram (N + 1) D) (x : Config N) :
    stripConfig hD = x ↔ diagramOutline hD = (outlineToConfig N).symm x :=
  (outlineToConfig N).eq_symm_apply.symm
private lemma isTASEPStep_iff_sitewise {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    IsTASEPStep k x y ↔ 0 < N ∧ ∀ r : Fin N, if r.val = k.val then x r = 0 ∧ y r = 1
      else if r.val + 1 = k.val then x r = 1 ∧ y r = 0 else y r = x r := by
  by_cases hN : 0 < N; swap; · simp [isTASEPStep_def, hN]
  have h01 := homSiteGenOffDiag_idxEquiv k y x
  rw [homSiteGenOffDiag_eq_kroneckerChain hN, kroneckerChain_idxEquiv] at h01
  have hm (r : Fin N) : (if r.val = k.val then Matrix.single (1 : Fin 2) 0 (1 : ℝ) else if
      r.val + 1 = k.val then Matrix.single 0 1 1 else 1) (y r) (x r) = if (if r.val = k.val then
      x r = 0 ∧ y r = 1 else if r.val + 1 = k.val then x r = 1 ∧ y r = 0 else y r = x r) then 1
      else 0 := by by_cases h1 : r.val = k.val <;> by_cases h2 : r.val + 1 = k.val <;>
        simp [h1, h2, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  simp_rw [hm, prod_boole] at h01; simpa [hN] using congrArg (· = (1 : ℝ)) h01.symm
private lemma incHeight_valid_iff {N : ℕ} {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    (k : Fin (N + 1)) : IsValidHeightProfile (fun j ↦ if j = k then H j + 1 else H j) ↔
      (∀ i : Fin N, i.succ = k → H i.castSucc = H k + 1) ∧
      (∀ i : Fin N, i.castSucc = k → H k = H i.succ) := by
  rw [isValidHeightProfile_iff] at hH ⊢; have hne (i : Fin N) := Fin.ne_of_lt i.castSucc_lt_succ
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun i hi ↦ by subst hi; have := h i; have := hH.2 i; simp [hne] at *; omega,
    fun i hi ↦ by subst hi; have := h i; have := hH.2 i; simp [(hne i).symm] at *; omega⟩,
    fun ⟨hL, hR⟩ ↦ ⟨by have := hH.1; split_ifs <;> omega, fun i ↦ by
      have := hH.2 i; by_cases h1 : i.castSucc = k
      · have := hR i h1; subst h1; simp [(hne i).symm]; omega
      · by_cases h2 : i.succ = k; · (have := hL i h2; subst h2; simp [hne i]; omega)
        · simp [h1, h2, this]⟩⟩
/-- Adjacency in `youngDigraph (N + 1)` means incrementing a single diagonal height by `1`. -/
theorem youngDigraph_adj_iff_diagHeight {N : ℕ} (D D' : StripDiagram N) :
    (youngDigraph (N + 1)).Adj D D' ↔ ∃ k : Fin (N + 1), ∀ j : Fin (N + 1), diagHeight (N + 1)
      D'.1 j = if j = k then diagHeight (N + 1) D.1 j + 1 else diagHeight (N + 1) D.1 j := by
  refine ⟨fun hadj ↦ ?_, fun ⟨k, hH'⟩ ↦ ?_⟩
  · obtain ⟨c, hcn, hins⟩ := youngDigraph_adj_iff.mp hadj
    have := mem_infiniteStrip.mp ((isStripDiagram_iff.mp D'.2).1 (hins ▸ mem_insert_self c D.1))
    let k : Fin (N + 1) := ⟨(c.2 - c.1).toNat, by omega⟩
    refine ⟨k, fun j ↦ ?_⟩; rw [diagHeight_def, diagHeight_def, hins, filter_insert]
    by_cases hjk : j = k
    · simp only [hjk, show c.2 - c.1 = (k : ℤ) by dsimp [k]; omega, ↓reduceIte]
      exact card_insert_of_notMem fun hm ↦ hcn (mem_filter.mp hm).1
    · simp [show c.2 - c.1 ≠ (j : ℤ) from fun h ↦ hjk (Fin.ext (by dsimp [k] at *; omega)), hjk]
  · let c : ℤ × ℤ := (diagHeight (N + 1) D.1 k, diagHeight (N + 1) D.1 k + k)
    refine youngDigraph_adj_iff.mpr ⟨c, fun hm ↦ by
      obtain ⟨k', hd, _⟩ := mem_diagramOfHeights.mp (eq_diagramOfHeights_diagHeight D.2 ▸ hm)
      obtain rfl : k' = k := Fin.ext (by dsimp [c] at hd; omega); dsimp [c] at *; omega, ?_⟩
    ext p; rw [mem_insert, eq_diagramOfHeights_diagHeight D'.2, eq_diagramOfHeights_diagHeight D.2]
    simp only [mem_diagramOfHeights, hH']; refine ⟨fun ⟨k', hd, h0, hlt⟩ ↦ ?_, (·.elim
      (fun hp ↦ ⟨k, by simp [hp, c], by simp [hp, c], by simp [hp, c]⟩)
      fun ⟨k', hd, h0, hlt⟩ ↦ ⟨k', hd, h0, by split_ifs <;> omega⟩)⟩
    by_cases hk : k' = k
    · subst hk; simp only [↓reduceIte] at hlt; exact (eq_or_ne p.1 (diagHeight (N + 1) D.1 k')).elim
        (fun hr ↦ .inl (Prod.ext hr (by dsimp [c]; omega))) fun _ ↦ .inr ⟨k', hd, h0, by omega⟩
    · simp only [hk, ↓reduceIte] at hlt; exact .inr ⟨k', hd, h0, hlt⟩
private lemma isTASEPStep_of_incHeight {N : ℕ} (hN : 1 ≤ N) {D D' : StripDiagram N}
    {k : Fin (N + 1)} (hH' : ∀ j, diagHeight (N + 1) D'.1 j = if j = k then
      diagHeight (N + 1) D.1 j + 1 else diagHeight (N + 1) D.1 j) :
    IsTASEPStep k (stripConfig D.2) (stripConfig D'.2) := by
  obtain ⟨hL, hR⟩ := (incHeight_valid_iff (isValidHeightProfile_diagHeight D.2) k).mp
    ((funext hH') ▸ isValidHeightProfile_diagHeight D'.2)
  rw [isTASEPStep_iff_sitewise]; refine ⟨hN, fun r ↦ ?_⟩
  have hv1 := stripConfig_apply_val D.2 r; have hv2 := stripConfig_apply_val D'.2 r
  rw [hH' r.castSucc, hH' r.succ] at hv2; have hne := Fin.ne_of_lt r.castSucc_lt_succ
  by_cases ha : r.castSucc = k
  · obtain rfl := ha; have := hR r rfl; simp only [↓reduceIte, hne.symm] at hv2
    simp only [show r.val = r.castSucc.val from rfl, ↓reduceIte]
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · by_cases hb : r.succ = k
    · obtain rfl := hb; have := hL r rfl; simp only [ha, ↓reduceIte] at hv2
      simp only [show r.val ≠ r.succ.val by simp, show r.val + 1 = r.succ.val from rfl, ↓reduceIte]
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · simp only [ha, hb, ↓reduceIte] at hv2; simp only [show r.val ≠ k.val from fun h ↦ ha
        (Fin.ext h), show r.val + 1 ≠ k.val from fun h ↦ hb (Fin.ext h), ↓reduceIte]
      exact Fin.ext (by omega)
/-- Digraph homomorphism $f : \mathrm{Y}_{N+1} \to \mathrm{X}_N$ for $1 \le N$. -/
def stripConfigHom {N : ℕ} (hN : 1 ≤ N) : (youngDigraph (N + 1)).Hom (tasepDigraph N) where
  toFun D := stripConfig D.2
  map_rel' {D D'} hadj := let ⟨k, hk⟩ := (youngDigraph_adj_iff_diagHeight D D').mp hadj
    (tasepDigraph_adj _ _).mpr ⟨k, isTASEPStep_of_incHeight hN hk⟩
@[simp] theorem stripConfigHom_apply {N : ℕ} (hN : 1 ≤ N) (D : StripDiagram N) :
    stripConfigHom hN D = stripConfig D.2 := by rfl
/-- Outgoing-edge covering bijection at every `D` in `youngDigraph (N + 1)` (`1 ≤ N`). -/
noncomputable def youngStepEquiv {N : ℕ} (hN : 1 ≤ N) (D : StripDiagram N) :
    {D' // (youngDigraph (N + 1)).Adj D D'} ≃
      {y : Config N // (tasepDigraph N).Adj (stripConfig D.2) y} :=
  Equiv.ofBijective (fun D' ↦ ⟨stripConfig D'.1.2, (stripConfigHom hN).map_rel D'.2⟩)
    ⟨fun D₁ D₂ h ↦ Subtype.ext (Subtype.ext <| by
      obtain ⟨_, hk₁⟩ := (youngDigraph_adj_iff_diagHeight D D₁.1).mp D₁.2
      obtain ⟨_, hk₂⟩ := (youngDigraph_adj_iff_diagHeight D D₂.1).mp D₂.2
      have hsc : stripConfig D₁.1.2 = stripConfig D₂.1.2 := congrArg Subtype.val h
      obtain rfl := (isTASEPStep_of_incHeight hN hk₁).gen_eq_of_same_endpoints
        (hsc ▸ isTASEPStep_of_incHeight hN hk₂)
      rw [eq_diagramOfHeights_diagHeight D₁.1.2, eq_diagramOfHeights_diagHeight D₂.1.2]
      exact congrArg _ (funext fun j ↦ (hk₁ j).trans (hk₂ j).symm)), fun y ↦ by
      obtain ⟨k, hk⟩ := (tasepDigraph_adj _ _).mp y.2; let H := diagHeight (N + 1) D.1
      let H' j := if j = k then H j + 1 else H j
      have hH := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight D.2)).2
      have hs := ((isTASEPStep_iff_sitewise k (stripConfig D.2) y.1).mp hk).2
      have hD' : IsStripDiagram (N + 1) (diagramOfHeights H') :=
        isStripDiagram_iff_exists_heightProfile.mpr ⟨H', (incHeight_valid_iff
          (isValidHeightProfile_diagHeight D.2) k).mpr ⟨fun i hi ↦ by
            subst hi; have hsi := hs i; have hv := stripConfig_apply_val D.2 i; have := (hH i).2
            simp only [Fin.val_succ, show i.val ≠ i.val + 1 by omega, ↓reduceIte] at hsi
            rw [hsi.1] at hv; dsimp [H] at *; omega, fun i hi ↦ by
            subst hi; have hsi := hs i; have hv := stripConfig_apply_val D.2 i; have := (hH i).1
            simp only [Fin.val_castSucc, ↓reduceIte] at hsi; rw [hsi.1] at hv
            dsimp [H] at *; omega⟩, rfl⟩
      have hd j := diagHeight_diagramOfHeights H' j
      exact ⟨⟨⟨_, hD'⟩, (youngDigraph_adj_iff_diagHeight D ⟨_, hD'⟩).mpr ⟨k, hd⟩⟩,
        Subtype.ext ((isTASEPStep_of_incHeight hN hd).eq_of_same_gen hk)⟩⟩
@[simp] theorem youngStepEquiv_apply_coe {N : ℕ} (hN : 1 ≤ N) (D : StripDiagram N)
    (D' : {D' // (youngDigraph (N + 1)).Adj D D'}) :
    (youngStepEquiv hN D D' : Config N) = stripConfig D'.1.2 := by rfl
private lemma liftYoungWalk {N : ℕ} (hN : 1 ≤ N) (D₁ : StripDiagram N) :
    ∀ {y : Config N} (p : ArrowWalk (tasepDigraph N).AdjHom (stripConfig D₁.2) y),
      ∃ D₂ : StripDiagram N, ∃ q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂,
        stripConfig D₂.2 = y ∧ q.vertices.map (stripConfigHom hN) = p.vertices
  | _, @Quiver.Path.nil _ .(_) _ => ⟨D₁, .nil D₁, rfl, by simp⟩
  | _, @Quiver.Path.cons _ .(_) _ _ y p e => by
    obtain ⟨D₂, q, hD₂, hv⟩ := liftYoungWalk hN D₁ p
    let nxt := (youngStepEquiv hN D₂).symm ⟨y, hD₂ ▸ e.down⟩
    have hy : stripConfig nxt.1.2 = y :=
      congrArg Subtype.val ((youngStepEquiv hN D₂).apply_symm_apply ⟨y, hD₂ ▸ e.down⟩)
    exact ⟨nxt.1, q.cons ⟨nxt.2⟩, hy, by simp [List.concat_eq_append, hv, hy]⟩
private lemma walk_heq_of_map {N : ℕ} (hN : 1 ≤ N) {D₁ : StripDiagram N} :
    ∀ {A₁ A₂ : StripDiagram N} (q₁ : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ A₁)
      (q₂ : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ A₂), q₁.vertices.map (stripConfigHom hN) =
      q₂.vertices.map (stripConfigHom hN) → A₁ = A₂ ∧ HEq q₁ q₂
  | _, _, @Quiver.Path.nil _ .(_) _, @Quiver.Path.nil _ .(_) _, _ => ⟨rfl, HEq.rfl⟩
  | _, _, @Quiver.Path.cons _ .(_) _ _ A₁ q₁ e₁, @Quiver.Path.cons _ .(_) _ _ A₂ q₂ e₂, h => by
    simp only [Quiver.Path.vertices, List.concat_eq_append, List.map_append,
      List.map_singleton] at h
    obtain ⟨hq, ha⟩ := List.append_inj' h (by simp)
    obtain ⟨rfl, hqeq⟩ := walk_heq_of_map hN q₁ q₂ hq; obtain rfl : q₁ = q₂ := eq_of_heq hqeq
    obtain rfl : A₁ = A₂ := congrArg Subtype.val ((youngStepEquiv hN _).injective (Subtype.ext
      (by simpa using ha) : youngStepEquiv hN _ ⟨A₁, e₁.down⟩ = youngStepEquiv hN _ ⟨A₂, e₂.down⟩))
    cases e₁; cases e₂; exact ⟨rfl, HEq.rfl⟩
  | _, _, @Quiver.Path.nil _ .(_) _, @Quiver.Path.cons _ .(_) _ _ _ _ _, h
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ _ _, @Quiver.Path.nil _ .(_) _, h =>
    absurd (congrArg List.length h) (by simp [List.concat_eq_append])
private noncomputable def walkCells {N : ℕ} {D₁ : StripDiagram N} :
    ∀ {D₂ : StripDiagram N}, ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂ → List (ℤ × ℤ)
  | _, @Quiver.Path.nil _ .(_) _ => []
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
      walkCells q ++ [Classical.choose (youngDigraph_adj_iff.mp e.down)]
private lemma walkCells_spec {N : ℕ} {D₁ : StripDiagram N} : ∀ {D₂ : StripDiagram N}
    (q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂), D₁.1 ⊆ D₂.1 ∧ (walkCells q).length =
      q.length ∧ (walkCells q).Nodup ∧ (∀ c, c ∈ walkCells q ↔ c ∈ D₂.1 \ D₁.1) ∧ ∀ ⦃i j : ℕ⦄
      (hi : i < (walkCells q).length) (hj : j < (walkCells q).length), i < j →
        ¬ ((walkCells q)[j] ≤ (walkCells q)[i])
  | _, @Quiver.Path.nil _ .(_) _ => ⟨Subset.rfl, rfl, List.nodup_nil,
      fun _ ↦ by simp [walkCells], fun _ _ _ hj _ ↦ by simp [walkCells] at hj⟩
  | _, @Quiver.Path.cons _ .(_) _ A B q e => by
    obtain ⟨hsub, hlen, hnd, hmem, hord⟩ := walkCells_spec q
    obtain ⟨hcn, hins⟩ := Classical.choose_spec (youngDigraph_adj_iff.mp e.down)
    set c := Classical.choose (youngDigraph_adj_iff.mp e.down)
    have hqt : walkCells (.cons q e) = walkCells q ++ [c] := rfl
    refine ⟨hsub.trans (hins ▸ subset_insert c _), by simp [hqt, hlen], List.nodup_append.mpr
      ⟨hnd, List.nodup_singleton _, fun x hx y hy h ↦ ?_⟩, fun x ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · rw [List.mem_singleton] at hy; subst hy h; exact hcn (mem_sdiff.mp ((hmem _).mp hx)).1
    · simp only [hqt, List.mem_append, List.mem_singleton, hmem, hins, mem_sdiff, mem_insert]
      exact ⟨(·.elim (fun h ↦ ⟨.inr h.1, h.2⟩) fun h ↦ by subst h; exact ⟨.inl rfl, (hcn <|
        hsub ·)⟩), fun ⟨hB, h1⟩ ↦ hB.elim .inr (.inl ⟨·, h1⟩)⟩
    · simp only [hqt, List.length_append, List.length_singleton] at hi hj; simp_rw [hqt]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjt | rfl
      · simp only [List.getElem_append_left (hij.trans hjt), List.getElem_append_left hjt]
        exact hord (hij.trans hjt) hjt hij
      · simp only [List.getElem_append_left hij, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton]; exact fun hle ↦ hcn ((isStripDiagram_iff.mp A.2).2.2
          (mem_sdiff.mp ((hmem _).mp (List.getElem_mem hij))).1
          ((isStripDiagram_iff.mp B.2).1 (hins ▸ mem_insert_self c _)) hle)
/-- Every walk from `D₁` to `D₂` in `youngDigraph (N + 1)` has length `(D₂ \ D₁).card`. -/
theorem youngArrowWalk_length_eq {N : ℕ} {D₁ D₂ : StripDiagram N}
    (q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂) : q.length = (D₂.1 \ D₁.1).card := by
  have ⟨_, hlen, hnd, hmem, _⟩ := walkCells_spec q
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]; congr 1; ext c; simp [hmem]
/-- Directed walks of length `(D₂ \ D₁).card` from `D₁` to `D₂` in `youngDigraph (N + 1)`
biject onto directed walks of length `(D₂ \ D₁).card` in `tasepDigraph N` (`1 ≤ N`). -/
noncomputable def youngArrowWalkEquivTASEP {N : ℕ} (hN : 1 ≤ N) (D₁ D₂ : StripDiagram N)
    (hsub : D₁.1 ⊆ D₂.1) :
    {q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂ // q.length = (D₂.1 \ D₁.1).card} ≃
      {p : ArrowWalk (tasepDigraph N).AdjHom (stripConfig D₁.2) (stripConfig D₂.2) //
        p.length = (D₂.1 \ D₁.1).card} :=
  Equiv.ofBijective (fun q ↦ ⟨(stripConfigHom hN).mapArrowWalk q.1,
    ((stripConfigHom hN).length_mapArrowWalk q.1).trans q.2⟩)
    ⟨fun ⟨q₁, _⟩ ⟨q₂, _⟩ heq ↦ Subtype.ext (eq_of_heq (walk_heq_of_map hN q₁ q₂
      (((Digraph.Hom.vertices_mapArrowWalk _ q₁).symm.trans (congrArg (·.1.vertices) heq)).trans
        (Digraph.Hom.vertices_mapArrowWalk _ q₂))).2),
      fun ⟨p, hp⟩ ↦ by
      obtain ⟨D₂', q, hD₂', hv⟩ := liftYoungWalk hN D₁ p
      have hlen : q.length = p.length := by simpa [ArrowWalk.length] using congrArg List.length hv
      have := card_sdiff_add_card_eq_card hsub
      have := card_sdiff_add_card_eq_card (walkCells_spec q).1
      rw [← youngArrowWalk_length_eq q] at this; obtain rfl : D₂' = D₂ := Subtype.ext
        (eq_of_isStripDiagram_of_card_eq_of_diagramOutline_eq D₂'.2 D₂.2 (by omega)
          ((outlineToConfig N).injective (by rwa [← stripConfig_def, ← stripConfig_def])))
      exact ⟨⟨q, hlen.trans hp⟩, Subtype.ext (ArrowWalk.vertices_injective
        ((Digraph.Hom.vertices_mapArrowWalk _ _).trans hv))⟩⟩
/-! ### 2. Bijection between `youngDigraph` walks and `SYT (D₂ \ D₁)` -/
private lemma walkCells_heq_of_eq {N : ℕ} {D₁ : StripDiagram N} : ∀ {D₂ D₂' : StripDiagram N}
    (q₁ : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂)
    (q₂ : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂'),
    walkCells q₁ = walkCells q₂ → D₂ = D₂' ∧ HEq q₁ q₂
  | _, _, @Quiver.Path.nil _ .(_) _, @Quiver.Path.nil _ .(_) _, _ => ⟨rfl, HEq.rfl⟩
  | _, _, @Quiver.Path.cons _ .(_) _ _ B₁ q₁ e₁, @Quiver.Path.cons _ .(_) _ _ B₂ q₂ e₂, h => by
    obtain ⟨hq, hc⟩ := List.append_inj' (show walkCells q₁ ++ [_] = walkCells q₂ ++ [_] from h)
      (by simp)
    obtain ⟨rfl, hqeq⟩ := walkCells_heq_of_eq q₁ q₂ hq; obtain rfl : q₁ = q₂ := eq_of_heq hqeq
    obtain rfl : B₁ = B₂ := Subtype.ext (by rw [(Classical.choose_spec
      (youngDigraph_adj_iff.mp e₁.down)).2, (Classical.choose_spec (youngDigraph_adj_iff.mp
      e₂.down)).2, List.singleton_inj.mp hc])
    cases e₁; cases e₂; exact ⟨rfl, HEq.rfl⟩
  | _, _, @Quiver.Path.nil _ .(_) _, @Quiver.Path.cons _ .(_) _ _ _ _ _, h
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ _ _, @Quiver.Path.nil _ .(_) _, h => by
    simp [walkCells] at h
private lemma exists_walk_of_sytPrefix {N : ℕ} {D₁ D₂ : StripDiagram N} (hsub : D₁.1 ⊆ D₂.1)
    (T : SYT (D₂.1 \ D₁.1)) : ∀ (k : ℕ) (_ : k ≤ (D₂.1 \ D₁.1).card), ∃ (A : StripDiagram N)
      (q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ A), A.1 = D₁.1 ∪ sytPrefixDiagram T k ∧
      walkCells q = List.ofFn fun i : Fin k ↦ (T.1.symm ⟨i.val, by omega⟩ : ℤ × ℤ)
  | 0, _ => ⟨D₁, .nil D₁, by simp, by simp [walkCells]⟩
  | k + 1, hk => by
    have hklt : k < (D₂.1 \ D₁.1).card := by omega
    obtain ⟨A, q, hA, hq⟩ := exists_walk_of_sytPrefix hsub T k hklt.le
    let c : ℤ × ℤ := (T.1.symm ⟨k, hklt⟩ : ℤ × ℤ)
    have h1 := isStripDiagram_iff.mp D₁.2; have h2 := isStripDiagram_iff.mp D₂.2
    have hA' : IsStripDiagram (N + 1) (D₁.1 ∪ sytPrefixDiagram T (k + 1)) := isStripDiagram_iff.mpr
      ⟨fun _ hp ↦ h2.1 ((mem_union.mp hp).elim (hsub ·) fun h ↦ (mem_sdiff.mp
        ((mem_sytPrefixDiagram T _ _).mp h).1).1), h1.2.1.trans subset_union_left, fun p q hq hp
        hle ↦ (mem_union.mp hq).elim (fun h ↦ mem_union_left _ (h1.2.2 h hp hle)) fun h ↦ by
        obtain ⟨hqD, hqlt⟩ := (mem_sytPrefixDiagram T _ q).mp h
        exact if hp1 : p ∈ D₁.1 then mem_union_left _ hp1 else mem_union_right _
          ((mem_sytPrefixDiagram T _ p).mpr ⟨mem_sdiff.mpr ⟨h2.2.2 (mem_sdiff.mp hqD).1 hp hle,
            hp1⟩, lt_of_le_of_lt (T.2 (Subtype.mk_le_mk.mpr hle)) hqlt⟩)⟩
    have hins : D₁.1 ∪ sytPrefixDiagram T (k + 1) = insert c A.1 := by
      simp only [hA, sytPrefixDiagram_succ T hklt, union_insert, c]
    have hadj : (youngDigraph (N + 1)).Adj A ⟨_, hA'⟩ := youngDigraph_adj_iff.mpr ⟨c, by
      rw [hA]; simp [c, (mem_sdiff.mp (T.1.symm ⟨k, hklt⟩).2).2,
        notMem_sytPrefixDiagram_symm T hklt], hins⟩
    have hsp := Classical.choose_spec (youngDigraph_adj_iff.mp hadj)
    have hce : Classical.choose (youngDigraph_adj_iff.mp hadj) = c := (mem_insert.mp (hins ▸
      Eq.mpr (congrArg (_ ∈ ·) hsp.2) (mem_insert_self _ A.1))).elim id (absurd · hsp.1)
    refine ⟨⟨_, hA'⟩, q.cons ⟨hadj⟩, rfl, ?_⟩; change walkCells q ++ [_] = _
    rw [hq, hce, List.ofFn_succ']; simp [List.concat_eq_append, c]
private noncomputable def walkToSYT {N : ℕ} (D₁ D₂ : StripDiagram N)
    (q : {q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂ // q.length = (D₂.1 \ D₁.1).card}) :
    SYT (D₂.1 \ D₁.1) :=
  let hs := walkCells_spec q.1; let hl := hs.2.1.trans q.2
  let e : Fin (D₂.1 \ D₁.1).card ≃ ↥(D₂.1 \ D₁.1) := Equiv.ofBijective
    (fun i ↦ ⟨(walkCells q.1)[i.val]'(by omega), (hs.2.2.2.1 _).mp (List.getElem_mem _)⟩)
    ⟨fun _ _ h ↦ Fin.ext (hs.2.2.1.getElem_inj_iff.mp (congrArg Subtype.val h)), fun ⟨c, hc⟩ ↦
      let ⟨i, _, heq⟩ := List.mem_iff_getElem.mp ((hs.2.2.2.1 c).mpr hc)
      ⟨⟨i, by omega⟩, Subtype.ext heq⟩⟩
  ⟨e.symm, fun a b hab ↦ by
    by_contra hlt; rw [not_le] at hlt
    have he (x : ↥(D₂.1 \ D₁.1)) : (walkCells q.1)[(e.symm x).val]'(by omega) = x.1 :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact hs.2.2.2.2 (by omega) (by omega) hlt (by rw [he a, he b]; exact hab)⟩
/-- Explicit bijection between `youngDigraph (N + 1)` walks `D₁ → D₂` and `SYT (D₂ \ D₁)`. -/
noncomputable def youngArrowWalkEquivSYT {N : ℕ} (D₁ D₂ : StripDiagram N) (hsub : D₁.1 ⊆ D₂.1) :
    {q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂ // q.length = (D₂.1 \ D₁.1).card} ≃
      SYT (D₂.1 \ D₁.1) :=
  have hval (q : {q : ArrowWalk (youngDigraph (N + 1)).AdjHom D₁ D₂ //
      q.length = (D₂.1 \ D₁.1).card}) {i : ℕ} (hi : i < (D₂.1 \ D₁.1).card) :
      ((walkToSYT D₁ D₂ q).1.symm ⟨i, hi⟩ : ℤ × ℤ) =
        (walkCells q.1)[i]'(by rw [(walkCells_spec q.1).2.1, q.2]; exact hi) := rfl
  Equiv.ofBijective (walkToSYT D₁ D₂) ⟨fun q₁ q₂ heq ↦ Subtype.ext (eq_of_heq
    (walkCells_heq_of_eq q₁.1 q₂.1 (List.ext_getElem (by rw [(walkCells_spec q₁.1).2.1,
      (walkCells_spec q₂.1).2.1, q₁.2, q₂.2]) fun i h1 _ ↦ by
      have hi : i < (D₂.1 \ D₁.1).card := by rw [(walkCells_spec q₁.1).2.1, q₁.2] at h1; exact h1
      have hs := congrArg (fun T : SYT (D₂.1 \ D₁.1) ↦ (T.1.symm ⟨i, hi⟩ : ℤ × ℤ)) heq
      rwa [hval q₁ hi, hval q₂ hi] at hs)).2), fun T ↦ by
    obtain ⟨A, q, hA, hq⟩ := exists_walk_of_sytPrefix hsub T (D₂.1 \ D₁.1).card le_rfl
    rw [sytPrefixDiagram_card_self, union_sdiff_of_subset hsub] at hA; obtain rfl : A = D₂ :=
      Subtype.ext hA; refine ⟨⟨q, youngArrowWalk_length_eq q⟩, Subtype.ext
        (Equiv.symm_bijective.injective ?_)⟩; ext i : 1; apply Subtype.ext
    rw [hval ⟨q, youngArrowWalk_length_eq q⟩ i.isLt]; simp_rw [hq, List.getElem_ofFn]⟩
/-! ### 3. Main walk-enumeration identity (`1 ≤ N`) and `N = 0` boundary witness -/
/-- For `1 ≤ N`, `D₁ ⊆ D₂` in `D_{N+1}` with outlines `g⁻¹(x), g⁻¹(y)` and `n = |D₂ \ D₁|`,
the number of `n`-step TASEP walks from `x` to `y` equals `|SYT (D₂ \ D₁)|`. -/
theorem walkCount_eq_sytCount {N : ℕ} (hN : 1 ≤ N) (x y : Config N) (D₁ D₂ : Diagram)
    (hD₁ : IsStripDiagram (N + 1) D₁) (hD₂ : IsStripDiagram (N + 1) D₂) (hsub : D₁ ⊆ D₂)
    (hx : diagramOutline hD₁ = (outlineToConfig N).symm x)
    (hy : diagramOutline hD₂ = (outlineToConfig N).symm y) (n : ℕ) (hn : n = (D₂ \ D₁).card) :
    walkCount N x y n = sytCount (D₂ \ D₁) := by
  subst hn; rw [walkCount_def, sytCount_def, ← (stripConfig_eq_iff hD₁ x).mpr hx,
    ← (stripConfig_eq_iff hD₂ y).mpr hy]
  exact Nat.card_congr ((youngArrowWalkEquivTASEP hN ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hsub).symm.trans
    (youngArrowWalkEquivSYT ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hsub))
/-- Boundary witness at `N = 0`: `shiftedStrip 1 1 ⊆ shiftedStrip 1 2` has `sytCount = 1`,
while `walkCount 0 x y 1 = 0`, confirming `1 ≤ N` is required in `walkCount_eq_sytCount`. -/
theorem errata_walkCount_zero_ne_sytCount (x y : Config 0) :
    let D₁ : Diagram := shiftedStrip 1 1; let D₂ : Diagram := shiftedStrip 1 2
    IsStripDiagram 1 D₁ ∧ IsStripDiagram 1 D₂ ∧ D₁ ⊆ D₂ ∧ (D₂ \ D₁).card = 1 ∧
      walkCount 0 x y 1 = 0 ∧ sytCount (D₂ \ D₁) = 1 := by
  have mkS (m : ℕ) (hm : 1 ≤ m) : IsStripDiagram 1 (shiftedStrip 1 m) := isStripDiagram_iff.mpr
    ⟨fun _ h ↦ by simp only [mem_coe, mem_shiftedStrip, mem_infiniteStrip] at h ⊢; omega,
     fun _ h ↦ by simp only [mem_baseRow, mem_shiftedStrip] at h ⊢; omega,
     fun _ _ hq hp ⟨_, _⟩ ↦ by simp only [mem_shiftedStrip, mem_infiniteStrip] at hq hp ⊢; omega⟩
  have hsd : shiftedStrip 1 2 \ shiftedStrip 1 1 = {(1, 1)} := by
    ext ⟨r, c⟩; simp only [mem_sdiff, mem_shiftedStrip, mem_singleton, Prod.mk.injEq]; omega
  refine ⟨mkS 1 le_rfl, mkS 2 (by omega), fun _ hp ↦ by simp only [mem_shiftedStrip] at hp ⊢; omega,
    by rw [hsd, card_singleton], by rw [walkCount_succ]; simp,
    by rw [hsd, sytCount_eq_linearExtensionCount]
       exact Order.linearExtensionCount_of_subsingleton _⟩
/-! ### 4. Closed walks, shifted shapes, and worked witnesses -/
/-- Fundamental zigzag strip $X_\xi$ associated to an outline $\xi \in \{\uparrow, \to\}^N$. -/
@[expose] def zigzagOfOutline {N : ℕ} (ξ : Outline N) : Diagram :=
  diagramOfHeights (fun k ↦ diagHeight (N + 1) (minStripDiagram ξ) k + 1) \ minStripDiagram ξ
lemma zigzagOfOutline_def {N : ℕ} (ξ : Outline N) : zigzagOfOutline ξ =
    diagramOfHeights (fun k ↦ diagHeight (N + 1) (minStripDiagram ξ) k + 1) \
      minStripDiagram ξ := rfl
@[simp] theorem mem_zigzagOfOutline {N : ℕ} (ξ : Outline N) (p : ℤ × ℤ) :
    p ∈ zigzagOfOutline ξ ↔ ∃ k : Fin (N + 1), p = ((diagHeight (N + 1) (minStripDiagram ξ) k : ℤ),
      (diagHeight (N + 1) (minStripDiagram ξ) k : ℤ) + (k : ℤ)) := by
  rw [zigzagOfOutline_def, mem_sdiff, mem_diagramOfHeights]
  nth_rw 2 [eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram ξ)]
  rw [mem_diagramOfHeights]; refine ⟨fun ⟨⟨k, hd, h0, hlt⟩, hnot⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have : (diagHeight (N + 1) (minStripDiagram ξ) k : ℤ) ≤ p.1 :=
      by_contra fun h ↦ hnot ⟨k, hd, h0, by omega⟩; exact ⟨k, Prod.ext (by omega) (by omega)⟩
  · refine hk ▸ ⟨⟨k, by simp, Int.natCast_nonneg _, by omega⟩, fun ⟨k', hd', _, _⟩ ↦ ?_⟩
    obtain rfl : k' = k := Fin.ext (by simp at hd'; omega); omega
/-- Skew differences between equal-outline strip diagrams are shifted shapes of
`zigzagOfOutline`. -/
theorem sdiff_eq_translateDiagram_shiftedShape {N : ℕ} {ξ : Outline N} {D₁ D₂ : Diagram}
    (hD₁ : IsStripDiagram (N + 1) D₁) (hD₂ : IsStripDiagram (N + 1) D₂) (hsub : D₁ ⊆ D₂)
    (h₁ : diagramOutline hD₁ = ξ) (h₂ : diagramOutline hD₂ = ξ) :
    let m₁ := diagHeight (N + 1) D₁ ⟨N, Nat.lt_succ_self N⟩ - 1
    let m₂ := diagHeight (N + 1) D₂ ⟨N, Nat.lt_succ_self N⟩ - 1
    D₂ \ D₁ = translateDiagram (m₁, m₁) (shiftedShape (zigzagOfOutline ξ) (m₂ - m₁)) := by
  intro m₁ m₂; have hHk {D} (hD : IsStripDiagram (N + 1) D) (ho : diagramOutline hD = ξ) k :
      diagHeight (N + 1) D k = (diagHeight (N + 1) D ⟨N, Nat.lt_succ_self N⟩ - 1) +
        diagHeight (N + 1) (minStripDiagram ξ) k := by
    have := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hD)).1
    rw [diagHeight_eq_last_add_sum hD k, ho, diagHeight_minStripDiagram]; omega
  have := (subset_iff_diagHeight_le hD₂ hD₁).mp hsub ⟨N, Nat.lt_succ_self N⟩
  have := (isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hD₁)).1
  ext p; rw [mem_sdiff, mem_translateDiagram, mem_shiftedShape]
  nth_rw 1 [eq_diagramOfHeights_diagHeight hD₂, eq_diagramOfHeights_diagHeight hD₁]
  simp only [mem_diagramOfHeights, mem_zigzagOfOutline]; refine ⟨fun ⟨⟨k, hd, h0, hlt⟩, hnot⟩ ↦ ?_,
    fun ⟨j, hj, k, hpt⟩ ↦ ?_⟩
  · rw [hHk hD₂ h₂ k] at hlt; have : (m₁ : ℤ) + diagHeight (N + 1) (minStripDiagram ξ) k ≤ p.1 :=
      by_contra fun h ↦ hnot ⟨k, hd, h0, by rw [hHk hD₁ h₁ k]; push_cast; omega⟩
    exact ⟨(p.1 - m₁ - diagHeight (N + 1) (minStripDiagram ξ) k).toNat, by omega, k,
      Prod.ext (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)⟩
  · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpt; simp only [Prod.fst_sub, Prod.snd_sub] at hp1 hp2
    exact ⟨⟨k, by omega, by omega, by rw [hHk hD₂ h₂ k]; push_cast; omega⟩, fun ⟨k', _, _, hlt⟩ ↦
      by rw [show k' = k from Fin.ext (by omega), hHk hD₁ h₁ k] at hlt; omega⟩
/-- Closed `m * (N + 1)`-step walks at `x : Config N` (`1 ≤ N`) enumerate SYTs of
`shiftedShape (zigzagOfOutline ((outlineToConfig N).symm x)) m`. -/
theorem closedWalkCount_eq_sytCount_shiftedShape {N : ℕ} (hN : 1 ≤ N) (x : Config N) (m : ℕ) :
    walkCount N x x (m * (N + 1)) =
      sytCount (shiftedShape (zigzagOfOutline ((outlineToConfig N).symm x)) m) := by
  let ξ := (outlineToConfig N).symm x; let hD₁ := isStripDiagram_minStripDiagram ξ
  let H₂ k := m + diagHeight (N + 1) (minStripDiagram ξ) k; let D₂ := diagramOfHeights H₂
  have hH₁ := isValidHeightProfile_iff.mp (isValidHeightProfile_diagHeight hD₁)
  have hD₂ : IsStripDiagram (N + 1) D₂ := isStripDiagram_iff_exists_heightProfile.mpr ⟨H₂,
    isValidHeightProfile_iff.mpr ⟨by have := hH₁.1; dsimp [H₂]; omega,
      fun i ↦ by have := hH₁.2 i; dsimp [H₂]; omega⟩, rfl⟩
  have hsub : minStripDiagram ξ ⊆ D₂ := (subset_iff_diagHeight_le hD₂ hD₁).mpr fun k ↦ by
    rw [diagHeight_diagramOfHeights]; dsimp [H₂]; omega
  have hout₁ := diagramOutline_minStripDiagram ξ
  have hout₂ : diagramOutline hD₂ = ξ := (outlineToConfig N).injective <| by
    ext i : 1; apply Fin.ext; have := outlineToConfig_diagramOutline_val hD₁ i; rw [hout₁] at this
    rw [outlineToConfig_diagramOutline_val, diagHeight_diagramOfHeights,
      diagHeight_diagramOfHeights]; dsimp [H₂]; omega
  have hlast : diagHeight (N + 1) (minStripDiagram ξ) ⟨N, Nat.lt_succ_self N⟩ = 1 := by
    rw [diagHeight_minStripDiagram]; simp
  have hsdiff := sdiff_eq_translateDiagram_shiftedShape hD₁ hD₂ hsub hout₁ hout₂
  dsimp only at hsdiff; rw [hlast, show diagHeight (N + 1) D₂ ⟨N, Nat.lt_succ_self N⟩ = m + 1 by
    simp only [D₂, H₂, diagHeight_diagramOfHeights, hlast], Nat.sub_self, Nat.add_sub_cancel,
    Nat.sub_zero, Nat.cast_zero, show ((0 : ℤ), (0 : ℤ)) = 0 from rfl,
    translateDiagram_zero] at hsdiff
  have hcard : (D₂ \ minStripDiagram ξ).card = m * (N + 1) := by
    have := card_sdiff_add_card_eq_card hsub; rw [card_eq_sum_diagHeight hD₂,
      card_eq_sum_diagHeight hD₁, sum_congr rfl fun k _ ↦ diagHeight_diagramOfHeights H₂ k,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_comm] at this
    omega
  rw [walkCount_eq_sytCount hN x x _ D₂ hD₁ hD₂ hsub hout₁ hout₂ _ hcard.symm, hsdiff]
/-- Closed walks from the completely empty configuration `0` recover shifted strips
`shiftedStrip (N + 1) m`. -/
theorem closedWalkCount_zero_eq_sytCount_shiftedStrip {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    walkCount N 0 0 (m * (N + 1)) = sytCount (shiftedStrip (N + 1) m) := by
  rw [closedWalkCount_eq_sytCount_shiftedShape hN 0 m]
  have hz : zigzagOfOutline ((outlineToConfig N).symm (0 : Config N)) =
      translateDiagram (1, 1) (baseRow (N + 1)) := by
    ext p; rw [mem_zigzagOfOutline, mem_translateDiagram, mem_baseRow]
    simp only [diagHeight_minStripDiagram, Equiv.apply_symm_apply, Pi.zero_apply, Fin.val_zero,
      ite_self, sum_const_zero, add_zero, Nat.cast_one, Prod.fst_sub, Prod.snd_sub]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ ⟨by simp, by simp, by have := k.isLt; omega⟩,
      fun ⟨_, _, _⟩ ↦ ⟨⟨(p.2 - 1).toNat, by omega⟩, Prod.ext (by omega) (by simp; omega)⟩⟩
  rw [hz, ← sytCount_translateDiagram (1, 1) (shiftedStrip (N + 1) m), ← shiftedShape_baseRow]
  congr 1; ext p; simp only [mem_shiftedShape, mem_translateDiagram, mem_baseRow, Prod.fst_sub,
    Prod.snd_sub]; exact ⟨fun ⟨j, hj, _⟩ ↦ ⟨j, hj, by omega, by omega, by omega⟩,
    fun ⟨j, hj, _⟩ ↦ ⟨j, hj, by omega, by omega, by omega⟩⟩
/-- Two-site lower strip diagram of diagonal heights `![2, 2, 1]` and outline `(0, 1)`. -/
def fig2D1 : Diagram := diagramOfHeights ![2, 2, 1]
/-- Two-site upper strip diagram of diagonal heights `![4, 4, 4]` and outline `(0, 0)`. -/
def fig2D2 : Diagram := diagramOfHeights ![4, 4, 4]
/-- Concrete two-site (`N = 2`) seven-step witness from `(0, 1)` to `(0, 0)` together with
vanishing of seven-step closed walks at `(0, 1)`. -/
theorem fig2_walkCount_eq_sytCount :
    ∃ (h1 : IsStripDiagram 3 fig2D1) (h2 : IsStripDiagram 3 fig2D2), fig2D1 ⊆ fig2D2 ∧
      (fig2D2 \ fig2D1).card = 7 ∧ stripConfig h1 = ![0, 1] ∧ stripConfig h2 = ![0, 0] ∧
      walkCount 2 ![0, 1] ![0, 0] 7 = sytCount (fig2D2 \ fig2D1) ∧
      0 < sytCount (fig2D2 \ fig2D1) ∧ walkCount 2 ![0, 1] ![0, 1] 7 = 0 := by
  have mkS (H : Fin 3 → ℕ) (h0 : 1 ≤ H 2) (hs : ∀ i : Fin 2, H i.succ ≤ H i.castSucc ∧
      H i.castSucc ≤ H i.succ + 1) : IsStripDiagram 3 (diagramOfHeights H) :=
    isStripDiagram_iff_exists_heightProfile.mpr ⟨H, isValidHeightProfile_iff.mpr ⟨h0, hs⟩, rfl⟩
  have h1 : IsStripDiagram 3 fig2D1 := mkS ![2, 2, 1] (by decide) fun i ↦ by fin_cases i <;> decide
  have h2 : IsStripDiagram 3 fig2D2 := mkS ![4, 4, 4] (by decide) fun i ↦ by fin_cases i <;> decide
  have hsub : fig2D1 ⊆ fig2D2 := (subset_iff_diagHeight_le h2 h1).mpr fun k ↦ by
    simp only [fig2D1, fig2D2, diagHeight_diagramOfHeights]; fin_cases k <;> decide
  have hc1 : fig2D1.card = 5 := by
    rw [card_eq_sum_diagHeight h1]; simp only [fig2D1, diagHeight_diagramOfHeights]; decide
  have hcard : (fig2D2 \ fig2D1).card = 7 := by
    have := card_sdiff_add_card_eq_card hsub; have : fig2D2.card = 12 := by
      rw [card_eq_sum_diagHeight h2]; simp only [fig2D2, diagHeight_diagramOfHeights]; decide
    omega
  have mkCfg {D : Diagram} (h : IsStripDiagram 3 D) (v : Config 2) (hv : ∀ i : Fin 2,
      diagHeight 3 D i.castSucc - diagHeight 3 D i.succ = (v i).val) : stripConfig h = v :=
    funext fun i ↦ Fin.ext (by simpa [stripConfig_apply_val] using hv i)
  have hs1 := mkCfg h1 ![0, 1] fun i ↦ by
    simp only [fig2D1, diagHeight_diagramOfHeights]; fin_cases i <;> rfl
  have hs2 := mkCfg h2 ![0, 0] fun i ↦ by
    simp only [fig2D2, diagHeight_diagramOfHeights]; fin_cases i <;> rfl
  refine ⟨h1, h2, hsub, hcard, hs1, hs2, walkCount_eq_sytCount (N := 2) (by omega) _ _ _ _ h1 h2
    hsub ((stripConfig_eq_iff h1 _).mp hs1) ((stripConfig_eq_iff h2 _).mp hs2) 7 hcard.symm,
    by rw [sytCount_eq_linearExtensionCount]; exact Order.linearExtensionCount_pos _, ?_⟩
  by_contra hne; have hpos := Nat.pos_of_ne_zero hne; rw [walkCount_def, Nat.card_pos_iff,
    ← hs1] at hpos; rcases hpos with ⟨⟨p, _⟩, _⟩
  obtain ⟨D', q, hD', hv⟩ := liftYoungWalk (by omega : 1 ≤ 2) ⟨fig2D1, h1⟩ p
  have hlen : q.length = p.length := by simpa [ArrowWalk.length] using congrArg List.length hv
  have hc' := card_sdiff_add_card_eq_card (walkCells_spec q).1
  rw [← youngArrowWalk_length_eq q, hc1, card_eq_sum_diagHeight D'.2, Fin.sum_univ_three] at hc'
  have hd := diagHeight_eq_last_add_sum D'.2
  rw [hd 0, hd 1, hd 2, (stripConfig_eq_iff D'.2 _).mp (hD'.trans hs1)] at hc'
  simp [Fin.sum_univ_two] at hc'; omega
/-- Concrete nontrivial closed-walk witness (`N = 2`, 3-step closed walk at `![0, 1]`). -/
theorem closedWalk2_walkCount_eq_sytCount : walkCount 2 ![0, 1] ![0, 1] 3 =
    sytCount (shiftedShape (zigzagOfOutline ((outlineToConfig 2).symm ![0, 1])) 1) ∧
    0 < walkCount 2 ![0, 1] ![0, 1] 3 := by
  have h := closedWalkCount_eq_sytCount_shiftedShape (N := 2) (by omega) ![0, 1] 1
  rw [one_mul] at h; exact ⟨h, h ▸ (sytCount_eq_linearExtensionCount _).symm ▸
    Order.linearExtensionCount_pos _⟩
/-! ### 5. Particle-hole reflection duality -/
/-- Particle-hole reflection $y_i = 1 - x_{N - 1 - i}$ on open-TASEP configurations. -/
@[expose] def particleHoleConfig {N : ℕ} (x : Config N) : Config N :=
  fun i ↦ ⟨1 - (x ⟨N - 1 - i.val, by omega⟩).val, by omega⟩
lemma particleHoleConfig_def {N : ℕ} (x : Config N) :
    particleHoleConfig x = fun i ↦ ⟨1 - (x ⟨N - 1 - i.val, by omega⟩).val, by omega⟩ := rfl
@[simp] theorem particleHoleConfig_apply_val {N : ℕ} (x : Config N) (i : Fin N) :
    (particleHoleConfig x i).val = 1 - (x ⟨N - 1 - i.val, by omega⟩).val := rfl
@[simp] theorem particleHoleConfig_involutive {N : ℕ} (x : Config N) :
    particleHoleConfig (particleHoleConfig x) = x := by
  ext i : 1; apply Fin.ext; simp only [particleHoleConfig_apply_val]; have := (x i).isLt
  rw [show (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N) = i from Fin.ext (by simp; omega)]; omega
private lemma mem_swap_diagHeight {N : ℕ} {H : Fin (N + 1) → ℕ} {r c : ℤ} {k : Fin (N + 1)}
    (hk : r - c = k) : (r, c) ∈ swapDiagram (diagramOfHeights H) ↔ 0 ≤ c ∧ c < H k := by
  rw [mem_swapDiagram, mem_diagramOfHeights]; simp only [Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨k', _, h0, hlt⟩ ↦ Fin.ext (by omega : k'.val = k.val) ▸ ⟨h0, hlt⟩,
    fun ⟨h0, hlt⟩ ↦ ⟨k, by omega, h0, hlt⟩⟩
private lemma diagSum_mono {N : ℕ} {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H) :
    ∀ {a b : ℕ} (_ : a ≤ b) (_ : b ≤ N), H ⟨a, by omega⟩ + a ≤ H ⟨b, by omega⟩ + b
  | _, 0, ha, _ => by obtain rfl := Nat.le_zero.mp ha; exact le_rfl
  | a, b + 1, ha, hb => (eq_or_lt_of_le ha).elim (fun h ↦ by subst h; exact le_rfl) fun _ ↦ by
    have := ((isValidHeightProfile_iff.mp hH).2 ⟨b, by omega⟩).2
    have := diagSum_mono hH (by omega : a ≤ b) (by omega); dsimp at *; omega
private lemma greedyOutlineFrom_swap_heights {N : ℕ} {H : Fin (N + 1) → ℕ}
    (hH : IsValidHeightProfile H) : ∀ (k : ℕ) (_ : k ≤ N),
      greedyOutlineFrom (swapDiagram (diagramOfHeights H))
        ((H ⟨k, by omega⟩ : ℤ) - 1 + k, (H ⟨k, by omega⟩ : ℤ) - 1) =
        (List.finRange k).reverse.map fun i : Fin k ↦
          if H ⟨i.val, by omega⟩ = H ⟨i.val + 1, by omega⟩ then .up else .right
  | 0, _ => by
    have hm {p : ℤ × ℤ} (hp : p ∈ swapDiagram (diagramOfHeights H)) : p.2 ≤ p.1 := by
      obtain ⟨_, hd, _⟩ := mem_diagramOfHeights.mp (mem_swapDiagram.mp hp); simp at hd; omega
    rw [greedyOutlineFrom_eq]; split_ifs with h1 h2 <;> [exact absurd (hm h1) (by omega);
      exact absurd (hm h2) (by omega); rfl]
  | k + 1, hk => by
    let i : Fin N := ⟨k, hk⟩; have hstep := (isValidHeightProfile_iff.mp hH).2 i
    have hc : i.castSucc = ⟨k, by omega⟩ := rfl; have h1 := hH.one_le i.succ
    set a : ℤ := (H i.succ : ℤ) - 1 + i.succ; set b : ℤ := (H i.succ : ℤ) - 1
    set p₀ : ℤ × ℤ := ((H ⟨k, by omega⟩ : ℤ) - 1 + k, (H ⟨k, by omega⟩ : ℤ) - 1)
    have hr : (a, b + 1) ∈ swapDiagram (diagramOfHeights H) ↔ H i.castSucc ≠ H i.succ := by
      rw [mem_swap_diagHeight (k := i.castSucc) (by dsimp [a, b]; omega)]; omega
    rw [show ((H ⟨k + 1, by omega⟩ : ℤ) - 1 + (k + 1 : ℕ), (H ⟨k + 1, by omega⟩ : ℤ) - 1) =
      (a, b) from rfl, greedyOutlineFrom_eq]
    have htail := greedyOutlineFrom_swap_heights hH k (by omega)
    have hlist : ((List.finRange (k + 1)).reverse.map fun j : Fin (k + 1) ↦
        if H ⟨j.val, by omega⟩ = H ⟨j.val + 1, by omega⟩ then OutlineStep.up else .right) =
        (if H i.castSucc = H i.succ then .up else .right) :: ((List.finRange k).reverse.map
          fun j : Fin k ↦ if H ⟨j.val, by omega⟩ = H ⟨j.val + 1, by omega⟩ then .up else .right) :=
      by simp [List.finRange_succ_last, List.map_map, Function.comp_def, i]
    by_cases heq : H i.castSucc = H i.succ
    · have hu : (a - 1, b) ∈ swapDiagram (diagramOfHeights H) :=
        (mem_swap_diagHeight (H := H) (k := i.castSucc) (by dsimp [a, b]; omega)).mpr (by omega)
      simp only [show (a, b + 1) ∉ swapDiagram (diagramOfHeights H) from (absurd heq <| hr.mp ·),
        hu, ↓reduceIte]
      rw [show (a - 1, b) = p₀ from Prod.ext (by dsimp [a, p₀]; rw [← hc, heq]; simp [i]; omega)
        (by dsimp [b, p₀]; rw [← hc, heq]), htail, hlist]; simp [heq]
    · have hdiff : H i.castSucc = H i.succ + 1 := by omega
      simp only [hr.mpr heq, ↓reduceIte]
      rw [show (a, b + 1) = p₀ from Prod.ext (by dsimp [a, p₀]; rw [← hc, hdiff]; simp [i])
        (by dsimp [b, p₀]; rw [← hc, hdiff]; omega), htail, hlist]; simp [heq]
/-- Particle-hole reflection on greedy outlines: under matrix-coordinate `swapDiagram` (matching
Cartesian $s(x, y) = (-y, -x)$), the greedy outline maps `stripConfig hD` to
`particleHoleConfig (stripConfig hD)`. -/
theorem greedyOutlineList_swapDiagram {N : ℕ} {D : Diagram} (hD : IsStripDiagram (N + 1) D) :
    greedyOutlineList (swapDiagram D) = (List.finRange N).map fun i : Fin N ↦
      (outlineToConfig N).symm (particleHoleConfig (stripConfig hD)) i := by
  have hne : (swapDiagram D).Nonempty := ⟨(0, 0), mem_swapDiagram.mpr
    ((isStripDiagram_iff.mp hD).2.1 (mem_baseRow.mpr ⟨rfl, le_rfl, by simp⟩))⟩
  have hH := isValidHeightProfile_diagHeight hD; have h1 := (isValidHeightProfile_iff.mp hH).1
  have hDeq := eq_diagramOfHeights_diagHeight hD; let m := diagHeight (N + 1) D ⟨N, by omega⟩
  have hbl : bottomLeftCell (swapDiagram D) hne = ((m : ℤ) - 1 + N, (m : ℤ) - 1) :=
    (bottomLeftCell_eq_iff hne).mpr ⟨hDeq.symm ▸ (mem_swap_diagHeight (H := diagHeight (N + 1) D)
      (k := ⟨N, by omega⟩) (by dsimp [m]; ring)).mpr (by omega), fun q hq ↦ by
        obtain ⟨k, hd, _, hlt⟩ := mem_diagramOfHeights.mp (hDeq ▸ mem_swapDiagram.mp hq)
        have hm := diagSum_mono hH (Nat.lt_succ_iff.mp k.isLt) le_rfl
        simp only [Prod.fst_swap, Prod.snd_swap] at hd hlt; dsimp [m] at hm ⊢; omega, fun c hc ↦ by
        have := mem_infiniteStrip.mp ((isStripDiagram_iff.mp hD).1 (mem_swapDiagram.mp hc))
        simp only [Prod.fst_swap, Prod.snd_swap] at this; omega⟩
  have hs := greedyOutlineFrom_swap_heights hH N le_rfl; rw [← hDeq] at hs
  simp only [greedyOutlineList_def, hne, ↓reduceDIte, hbl]; rw [hs]
  refine List.ext_getElem (by simp) fun j _ hj2 ↦ ?_
  simp only [List.length_map, List.length_finRange] at hj2
  simp only [List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange,
    Fin.cast_mk, outlineToConfig_symm_apply]
  let idx : Fin N := ⟨N - 1 - j, by omega⟩; have hstep := (isValidHeightProfile_iff.mp hH).2 idx
  have hph : (particleHoleConfig (stripConfig hD) ⟨j, hj2⟩).val =
      1 - (diagHeight (N + 1) D idx.castSucc - diagHeight (N + 1) D idx.succ) := by
    rw [particleHoleConfig_apply_val]; convert congrArg (1 - ·) (stripConfig_apply_val hD idx)
      using 2
  change (if diagHeight (N + 1) D idx.castSucc = diagHeight (N + 1) D idx.succ
      then OutlineStep.up else OutlineStep.right) = _
  by_cases heq : diagHeight (N + 1) D idx.castSucc = diagHeight (N + 1) D idx.succ
  · have hc1 : particleHoleConfig (stripConfig hD) ⟨j, hj2⟩ = 1 := Fin.ext (by rw [hph, heq]; simp)
    simp [heq, hc1]
  · have hc0 : particleHoleConfig (stripConfig hD) ⟨j, hj2⟩ = 0 := Fin.ext (by rw [hph]; omega)
    simp [heq, hc0]
/-- Particle-hole symmetry reverses site index (`k ↦ N - k`) on TASEP steps. -/
theorem isTASEPStep_particleHoleConfig {N : ℕ} (k : Fin (N + 1)) (x y : Config N) :
    IsTASEPStep k (particleHoleConfig x) (particleHoleConfig y) ↔
      IsTASEPStep ⟨N - k.val, by omega⟩ x y := by
  have mp (k : Fin (N + 1)) (u v : Config N)
      (h : IsTASEPStep k (particleHoleConfig u) (particleHoleConfig v)) :
      IsTASEPStep ⟨N - k.val, by omega⟩ u v := by
    obtain ⟨hN, hs⟩ := (isTASEPStep_iff_sitewise k _ _).mp h; rw [isTASEPStep_iff_sitewise]
    refine ⟨hN, fun r ↦ ?_⟩; let r' : Fin N := ⟨N - 1 - r.val, by omega⟩
    have hr' : (⟨N - 1 - r'.val, by omega⟩ : Fin N) = r := Fin.ext (by simp [r']; omega)
    have hsr := hs r'; simp only [Fin.ext_iff, particleHoleConfig_apply_val, hr', Fin.val_zero,
      Fin.val_one] at hsr ⊢; have := (u r).isLt; have := (v r).isLt
    dsimp only [r'] at hsr; split_ifs at hsr ⊢ <;> omega
  refine ⟨mp k x y, fun h ↦ ?_⟩
  have h2 := mp ⟨N - k.val, by omega⟩ (particleHoleConfig x) (particleHoleConfig y)
    (by rwa [particleHoleConfig_involutive, particleHoleConfig_involutive])
  rwa [show (⟨N - (⟨N - k.val, by omega⟩ : Fin (N + 1)).val, by omega⟩ : Fin (N + 1)) = k from
    Fin.ext (by simp; omega)] at h2
/-- Particle-hole involution is an automorphism of `tasepDigraph N` and preserves walk counts. -/
theorem walkCount_particleHoleConfig {N : ℕ} (x y : Config N) (n : ℕ) :
    walkCount N (particleHoleConfig x) (particleHoleConfig y) n = walkCount N x y n := by
  have hadj (u v : Config N) : (tasepDigraph N).Adj (particleHoleConfig u)
      (particleHoleConfig v) ↔ (tasepDigraph N).Adj u v := by
    simp only [tasepDigraph_adj]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨_, (isTASEPStep_particleHoleConfig k u v).mp hk⟩, fun ⟨k, hk⟩ ↦
      ⟨⟨N - k.val, by omega⟩, (isTASEPStep_particleHoleConfig _ u v).mpr
        (by simpa [show N - (N - k.val) = k.val by omega] using hk)⟩⟩
  induction n generalizing x with
  | zero =>
    simp [walkCount_zero, (Function.Involutive.injective particleHoleConfig_involutive).eq_iff]
  | succ n ih => simp only [walkCount_succ]; exact (Fintype.sum_equiv ⟨particleHoleConfig,
      particleHoleConfig, particleHoleConfig_involutive, particleHoleConfig_involutive⟩ _ _
      fun z ↦ by simp only [Equiv.coe_fn_mk, hadj, ih z]).symm
/-- `sytCount` of a skew shape `D₂ \ D₁` is invariant under both `swapDiagram` and
`antiDiagReflectDiagram`, matching `walkCount_particleHoleConfig`. -/
theorem sytCount_swapDiagram_sdiff (D₁ D₂ : Diagram) :
    sytCount (swapDiagram D₂ \ swapDiagram D₁) = sytCount (D₂ \ D₁) ∧
      sytCount (antiDiagReflectDiagram D₂ \ antiDiagReflectDiagram D₁) = sytCount (D₂ \ D₁) := by
  rw [show swapDiagram D₂ \ swapDiagram D₁ = swapDiagram (D₂ \ D₁) by ext; simp,
    show antiDiagReflectDiagram D₂ \ antiDiagReflectDiagram D₁ = antiDiagReflectDiagram (D₂ \ D₁) by
      ext; simp, sytCount_swapDiagram, sytCount_antiDiagReflectDiagram]; exact ⟨rfl, rfl⟩
end Papers.arxiv_2605_29520
