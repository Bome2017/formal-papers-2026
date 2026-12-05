module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.AlgoParamBFSBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timestamped Slab BFS (`bfsSlabM`) and Zone-Bounded Amortized Complexity

Implements `bfsSlabM` and proves `eval_bfsSlabM`: visiting every arrangement face meeting
`T.toOpenSet`, emitting clipped qualifying faces and edges, and partitioning visited faces into
interior faces (`cellOpen f ⊆ T.toOpenSet`) and boundary faces (`O(k)` per slab via the 2D Zone
Theorem).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 3: Timestamped slab BFS (`bfsSlabM`) and zone-bounded amortized complexity -/

private def bfsSlabEmitEdgeM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) (edgeQual : Array Bool) (slabHPs : ConvexRegionData R)
    (h : ℕ) (acc : PlanarRegionData R) : GeomM R (PlanarRegionData R) :=
  match (D.hedges[h]!).supp with
  | .arrLine i =>
    if edgeQual[h]! then do
      let eReg ← edgeToRegionM LsArr D i h
      pure ((slabHPs ++ eReg) :: acc)
    else pure acc
  | _ => pure acc

private def bfsSlabVisitTwinM {R : Type} [Inhabited R] (D : LineArrDCEL R)
    (T : BowtieSlab R) (stamp : ℕ) (h : ℕ) (vis : Array ℕ) (q : List ℕ) :
    GeomM R (Array ℕ × List ℕ) :=
  match (D.hedges[h]!).twin with
  | none => pure (vis, q)
  | some hTw =>
    let g := (D.hedges[hTw]!).face
    if vis[g]! == stamp then pure (vis, q)
    else do
      let ok ← segMeetsSlabOpenM D.hedges[h]! T
      if ok then pure (vis.set! g stamp, g :: q) else pure (vis, q)

private def bfsSlabEmitFaceM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) (hourArr : Array ℕ) (hTarget : ℕ)
    (slabHPs : ConvexRegionData R) (f : ℕ) (acc : PlanarRegionData R) :
    GeomM R (PlanarRegionData R) :=
  if hourArr[f]! ≥ hTarget then do
    let fReg ← faceToRegionM LsArr D f
    pure ((slabHPs ++ fReg) :: acc)
  else pure acc

private def bfsSlabScanM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) (edgeQual : Array Bool) (T : BowtieSlab R)
    (slabHPs : ConvexRegionData R) (stamp : ℕ) :
    List ℕ → Array ℕ → List ℕ → PlanarRegionData R →
      GeomM R (Array ℕ × List ℕ × PlanarRegionData R)
  | [], vis, q, acc => pure (vis, q, acc)
  | h :: rest, vis, q, acc => do
    gTick
    let acc1 ← bfsSlabEmitEdgeM LsArr D edgeQual slabHPs h acc
    let (vis1, q1) ← bfsSlabVisitTwinM D T stamp h vis q
    bfsSlabScanM LsArr D edgeQual T slabHPs stamp rest vis1 q1 acc1

private def bfsSlabLoopM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) (hourArr : Array ℕ) (edgeQual : Array Bool) (hTarget : ℕ)
    (T : BowtieSlab R) (slabHPs : ConvexRegionData R) (stamp : ℕ) :
    ℕ → Array ℕ → List ℕ → PlanarRegionData R → GeomM R (Array ℕ × PlanarRegionData R)
  | 0, vis, _, acc => pure (vis, acc)
  | _ + 1, vis, [], acc => pure (vis, acc)
  | fuel + 1, vis, f :: qRest, acc => do
    gTick
    let acc1 ← bfsSlabEmitFaceM LsArr D hourArr hTarget slabHPs f acc
    let (vis1, q1, acc2) ← bfsSlabScanM LsArr D edgeQual T slabHPs stamp D.faces[f]! vis qRest acc1
    bfsSlabLoopM LsArr D hourArr edgeQual hTarget T slabHPs stamp fuel vis1 q1 acc2

/-- Timestamped DCEL BFS inside a single slab `T` starting from `fSeed`. Emits clipped qualifying
faces and edges meeting `T.toOpenSet`, returning `(visStamp', regions)` without resetting
`visStamp`. -/
def bfsSlabM {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (D : LineArrDCEL R)
    (hourArr : Array ℕ) (edgeQual : Array Bool) (hTarget : ℕ) (T : BowtieSlab R)
    (slabHPs : ConvexRegionData R) (stamp : ℕ) (visStamp : Array ℕ) (fSeed : ℕ) :
    GeomM R (Array ℕ × PlanarRegionData R) :=
  bfsSlabLoopM LsArr D hourArr edgeQual hTarget T slabHPs stamp D.faces.size
    (visStamp.set! fSeed stamp) [fSeed] []

/-- Any face whose open cell meets `T.toOpenSet` without being contained in `T.toOpenSet` meets
one of the `≤ 4` boundary lines of `T`, and that boundary line is distinct from every active
arrangement line and bounding-box wall of `D`. -/
private theorem slab_boundary_faces_deg_le {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign) (T : BowtieSlab ℝ)
    (fs : List ℕ) (hnd : fs.Nodup)
    (hspec : ∀ f ∈ fs, f < D.faces.size ∧
      (∃ p ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) p) ∧
      (∃ q ∉ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q)) :
    (fs.map fun f ↦ (D.faces[f]!).length).sum ≤ 40 * Ls.length + 168 := by
  classical
  -- Each `f ∈ fs` has `p ∈ cellOpen f ∩ T.toOpenSet` and `q ∈ cellOpen f \ T.toOpenSet`.
  -- The segment `[p, q] ⊆ cellOpen f` hits one of the ≤ 4 boundary lines of `T` at a point `r ∈
  -- cellOpen f`.
  let bdyLines : List Line2D :=
    [⟨T.lower.a, -1, -T.lower.b, Or.inr (by norm_num)⟩,
     ⟨T.upper.a, -1, -T.upper.b, Or.inr (by norm_num)⟩] ++
    (match T.xLo with | none => [] | some a => [Line2D.vertical a]) ++
    (match T.xHi with | none => [] | some b => [Line2D.vertical b])
  have hbdy_len : bdyLines.length ≤ 4 := by
    dsimp only [bdyLines]; cases T.xLo <;> cases T.xHi <;> simp
  have hex_bdy : ∀ f ∈ fs, ∃ ℓ ∈ bdyLines, ∃ r : Pt,
      ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r := by
    intro f hf
    obtain ⟨_, ⟨p, hpT, hpO⟩, ⟨q, hqNT, hqO⟩⟩ := hspec f hf
    have hseg_open : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        cellOpen Ls Ls.length D.xm D.ym (faceSign f) ((1 - t) • p + t • q) := by
      intro t ht0 ht1 s hs
      have h1 := hpO s hs; have h2 := hqO s hs
      rw [lineSat_iff_eval, Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1 h2
      by_cases ht : t = 0
      · subst ht; simpa using h1
      · split_ifs at h1 h2 ⊢
        · nlinarith [mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) h2,
          mul_nonneg (sub_nonneg.2 ht1) h1.le]
        · nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne ht0 (Ne.symm ht)) h2,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) h1.le]
    have hhit : ∀ ℓ : Line2D, ℓ ∈ bdyLines →
      (ℓ.eval p < 0 ∧ 0 ≤ ℓ.eval q ∨ 0 < ℓ.eval p ∧ ℓ.eval q ≤ 0) →
        ∃ ℓ' ∈ bdyLines, ∃ r : Pt, ℓ'.eval r = 0 ∧
          cellOpen Ls Ls.length D.xm D.ym (faceSign f) r := by
      intro ℓ hℓ hsign
      set t : ℝ := ℓ.eval p / (ℓ.eval p - ℓ.eval q)
      have hden : ℓ.eval p - ℓ.eval q ≠ 0 := by rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have ht0 : 0 ≤ t := by
        dsimp only [t]; rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg_of_nonpos h1.le (by linarith)
        · exact div_nonneg h1.le (by linarith)
      have ht1 : t ≤ 1 := by
        dsimp only [t]; rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (div_le_one_of_neg (by linarith)).2 (by linarith)
        · exact (div_le_one (by linarith)).2 (by linarith)
      refine ⟨ℓ, hℓ, (1 - t) • p + t • q, ?_, hseg_open t ht0 ht1⟩
      rw [Line2D.eval_affine_comb]; dsimp only [t]; field_simp [hden]; ring
    simp only [BowtieSlab.mem_toOpenSet_iff, inOpenSlab_iff, AffineData.eval_coords, not_and_or,
      not_lt] at hpT hqNT
    rcases hqNT with hbadX | hbadY
    · rcases hbadX with hbadLo | hbadHi
      · push Not at hbadLo; obtain ⟨a, ha, hqa⟩ := hbadLo
        have hpa := hpT.1.1 a ha
        apply hhit (Line2D.vertical a) (by simp [bdyLines, ha])
        right; simp only [Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
          Line2D.eval_coords, one_mul, zero_mul, add_zero]
        exact ⟨by linarith, by linarith⟩
      · push Not at hbadHi; obtain ⟨b, hb, hqb⟩ := hbadHi
        have hpb := hpT.1.2 b hb
        apply hhit (Line2D.vertical b) (by simp [bdyLines, hb])
        left; simp only [Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
          Line2D.eval_coords, one_mul, zero_mul, add_zero]
        exact ⟨by linarith, by linarith⟩
    · rcases hbadY with hbadL | hbadU
      · apply hhit ⟨T.lower.a, -1, -T.lower.b, Or.inr (by norm_num)⟩ (by simp [bdyLines])
        left; simp only [Line2D.eval_coords]; exact ⟨by linarith [hpT.2.1], by linarith⟩
      · apply hhit ⟨T.upper.a, -1, -T.upper.b, Or.inr (by norm_num)⟩ (by simp [bdyLines])
        right; simp only [Line2D.eval_coords]; exact ⟨by linarith [hpT.2.2], by linarith⟩
  -- Bound the sum of degrees over `fs` by summing over `ℓ ∈ bdyLines`!
  have hsum_lines : ∀ LsB : List Line2D,
      ((fs.filter fun f ↦ ∃ ℓ ∈ LsB, ∃ r : Pt,
        ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r).map
          fun f ↦ (D.faces[f]!).length).sum ≤ LsB.length * (10 * Ls.length + 42) := by
    intro LsB
    induction LsB with
    | nil => simp
    | cons ℓ rest ih =>
      set fsHead := fs.filter fun f ↦
        ∃ r : Pt, ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r
      set fsRest := fs.filter fun f ↦
        ∃ ℓ' ∈ rest, ∃ r : Pt, ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r
      set fsUnion := fs.filter fun f ↦
        ∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt, ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r
      have hle_union : (fsUnion.map fun f ↦ (D.faces[f]!).length).sum ≤
          (fsHead.map fun f ↦ (D.faces[f]!).length).sum +
          (fsRest.map fun f ↦ (D.faces[f]!).length).sum := by
        suffices ∀ L : List ℕ,
            ((L.filter fun f ↦ ∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt,
                ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r).map
                fun f ↦ (D.faces[f]!).length).sum ≤
            ((L.filter fun f ↦ ∃ r : Pt,
                ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r).map
                fun f ↦ (D.faces[f]!).length).sum +
            ((L.filter fun f ↦ ∃ ℓ' ∈ rest, ∃ r : Pt,
                ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r).map
                fun f ↦ (D.faces[f]!).length).sum from this fs
        intro L; induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.filter_cons]
          by_cases h1 : ∃ r : Pt, ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r
          · by_cases h2 : ∃ ℓ' ∈ rest, ∃ r : Pt,
                ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r
            · have hu : ∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt,
                  ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r :=
                ⟨ℓ, List.mem_cons_self, h1⟩
              simp only [hu, h1, h2, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
            · have hu : ∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt,
                  ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r :=
                ⟨ℓ, List.mem_cons_self, h1⟩
              simp only [hu, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]; omega
          · by_cases h2 : ∃ ℓ' ∈ rest, ∃ r : Pt,
                ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r
            · have hu : ∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt,
                  ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r := by
                obtain ⟨ℓ', hℓ', hr⟩ := h2; exact ⟨ℓ', List.mem_cons_of_mem ℓ hℓ', hr⟩
              simp only [hu, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]; omega
            · have hu : ¬∃ ℓ' ∈ ℓ :: rest, ∃ r : Pt,
                  ℓ'.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign x) r := by
                rintro ⟨ℓ', hℓ', hr⟩
                rcases List.mem_cons.1 hℓ' with rfl | hm
                · exact h1 hr
                · exact h2 ⟨ℓ', hm, hr⟩
              simp only [hu, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      have hhead_le : (fsHead.map fun f ↦ (D.faces[f]!).length).sum ≤ 10 * Ls.length + 42 := by
        cases hfh : fsHead with
        | nil => simp
        | cons f0 _ =>
          have hf0 : f0 ∈ fsHead := by rw [hfh]; exact List.mem_cons_self
          obtain ⟨_, r0, hr0_ev, hr0_open⟩ := by
            simpa [fsHead] using hf0
          have hne_ℓ : ∀ s : EdgeSupport, ValidSupport Ls.length s →
              (s.toLine Ls D.xm D.ym).toSet ≠ ℓ.toSet := by
            intro s hs heq
            have hr0_in : r0 ∈ (s.toLine Ls D.xm D.ym).toSet := by
              rw [heq, Line2D.mem_toSet_iff_eval]; exact hr0_ev
            rw [Line2D.mem_toSet_iff_eval] at hr0_in
            have hsat := hr0_open s hs; rw [lineSat_iff_eval, hr0_in] at hsat
            split_ifs at hsat <;> linarith
          rw [← hfh]
          exact sum_zone_deg_le_line hV ℓ hne_ℓ fsHead (hnd.filter _) fun f hf ↦ by
            have hf' := List.mem_filter.1 hf
            obtain ⟨r, hr0, hro⟩ := of_decide_eq_true hf'.2
            exact ⟨(hspec f hf'.1).1, r, hr0, cellOpen_subset_cellClosed hro⟩
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * (10 * Ls.length + 42) =
          rest.length * (10 * Ls.length + 42) + (10 * Ls.length + 42) := by ring
      omega
  have hfilt_eq : fs.filter (fun f ↦ ∃ ℓ ∈ bdyLines, ∃ r : Pt,
      ℓ.eval r = 0 ∧ cellOpen Ls Ls.length D.xm D.ym (faceSign f) r) = fs :=
    List.filter_eq_self.2 fun f hf ↦ decide_eq_true (hex_bdy f hf)
  have hb := hsum_lines bdyLines
  rw [hfilt_eq] at hb
  have hmul : bdyLines.length * (10 * Ls.length + 42) ≤ 4 * (10 * Ls.length + 42) :=
    Nat.mul_le_mul_right _ hbdy_len
  omega

/-- **Complete specification and interior/boundary complexity split of `bfsSlabM`**. -/
theorem eval_bfsSlabM {H : List DoubleWedge} {Ls : List NonVerticalLine}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign)
    {hourArr : Array ℕ} {edgeQual : Array Bool}
    (hH_kind : ∀ h ∈ H, h.kind = .hourglass)
    (hH_lines : ∀ h ∈ H, h.line₁ ∈ Ls ∧ h.line₂ ∈ Ls)
    (hcnt : ∀ f < D.faces.size, hourArr[f]! = exactHourCount H D f)
    (heq_ok : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length,
      (D.hedges[h]!).supp = .arrLine i →
        (edgeQual[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ H.length))
    {T : BowtieSlab ℝ} {slabHPs : ConvexRegionData ℝ} (hSHP : slabHPs.toSet = T.toSet)
    {stamp : ℕ} {visStamp : Array ℕ} (hvis_sz : visStamp.size = D.faces.size)
    (hvis_lt : ∀ f < D.faces.size, visStamp[f]! < stamp)
    {fSeed : ℕ} (hfSeed : fSeed < D.faces.size)
    (hfSeed_hit : ∃ p ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign fSeed) p) :
    let res := (bfsSlabM (Ls.map NonVerticalLine.toData).toArray D hourArr edgeQual H.length
      T slabHPs stamp visStamp fSeed).eval realGeomOracle
    res.1.size = D.faces.size ∧
    (∀ f < D.faces.size, res.1[f]! ≤ stamp) ∧
    (∀ p ∈ res.2.toSet, p ∈ T.toSet ∧ ∀ h ∈ H, p ∈ h.toSet) ∧
    (∀ f < D.faces.size, (∃ q ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q) →
      (∀ p ∈ T.toSet, (∀ j < Ls.length, lineSatClosed (faceSign f j) (getLine Ls j).toLine2D p) →
        hourArr[f]! ≥ H.length → p ∈ res.2.toSet) ∧
      (∀ h ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        ∀ p ∈ T.toSet, (getLine Ls i).toLine2D.eval p = 0 →
        (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) →
        (∀ d ∈ H, p ∈ d.toSet) → p ∈ res.2.toSet)) ∧
    ∃ procInt : List ℕ,
      procInt.Nodup ∧
      (∀ f ∈ procInt, f < D.faces.size ∧
        ∀ q, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q → q ∈ T.toOpenSet) ∧
      (bfsSlabM (Ls.map NonVerticalLine.toData).toArray D hourArr edgeQual H.length
        T slabHPs stamp visStamp fSeed).countQueries realGeomOracle ≤
        75 * (procInt.map fun f ↦ (D.faces[f]!).length).sum + 3000 * Ls.length + 12600 := by
  classical
  set LsArr := (Ls.map NonVerticalLine.toData).toArray
  have hcb0 : countBowties H = 0 := by
    simp only [countBowties_eq_filter, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd; simp [hH_kind d hd]
  have hch_len : countHourglasses H = H.length := by
    have hfilt : H.filter (fun d ↦ d.kind == .hourglass) = H :=
      List.filter_eq_self.2 fun d hd ↦ by simp [hH_kind d hd]
    rw [countHourglasses_eq_filter, hfilt]
  have hhour_all : ∀ p : Pt, pointHourCountClosed H p ≥ H.length ↔ ∀ d ∈ H, p ∈ d.toSet := by
    intro p
    have h1 := pointCountsClosed_ge_all_iff H p
    rw [hcb0, hch_len] at h1
    exact ⟨fun h ↦ h1.1 ⟨Nat.zero_le _, h⟩, fun h ↦ (h1.2 h).2⟩
  -- Monotonicity of hourglass membership from strict open-facet signs to weak closed signs.
  have hhour_edge_mono : ∀ {f i : ℕ} {q r : Pt} {d : DoubleWedge},
      d ∈ H → i < Ls.length →
      (getLine Ls i).toLine2D.eval q = 0 → (getLine Ls i).toLine2D.eval r = 0 →
      (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D q) →
      (∀ j < Ls.length, lineSatClosed (faceSign f j) (getLine Ls j).toLine2D r) →
      q ∈ d.toSet → r ∈ d.toSet := by
    intro f i q r d hd hi hqi hri hq_sat hr_sat hqd
    obtain ⟨hl1, hl2⟩ := hH_lines d hd
    obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.1 hl1
    obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.1 hl2
    rw [← getLine_eq_getElem hi₁] at h1eq; rw [← getLine_eq_getElem hi₂] at h2eq
    by_cases h1i : i₁ = i
    · exact (mem_doubleWedge_on_line d r (Or.inl (by rw [← h1eq, h1i]; exact hri))).1
    · by_cases h2i : i₂ = i
      · exact (mem_doubleWedge_on_line d r (Or.inr (by rw [← h2eq, h2i]; exact hri))).1
      · have hq1 := hq_sat i₁ hi₁ h1i; have hq2 := hq_sat i₂ hi₂ h2i
        have hr1 := hr_sat i₁ hi₁; have hr2 := hr_sat i₂ hi₂
        rw [h1eq] at hq1 hr1; rw [h2eq] at hq2 hr2
        have hkd := hH_kind d hd
        rw [d.mem_toSet_hourglass_iff hkd] at hqd ⊢
        simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
          NonVerticalLine.eval_coords] at hqd ⊢
        simp only [lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hq1 hq2
        simp only [lineSatClosed_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hr1 hr2
        cases hs1 : faceSign f i₁ <;> cases hs2 : faceSign f i₂ <;>
          simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at hq1 hq2 hr1 hr2
        · left; exact max_le (by linarith) (by linarith)
        · exfalso; rcases hqd with h | h
          · linarith [le_max_right (d.line₁.slope * q 0 + d.line₁.intercept)
              (d.line₂.slope * q 0 + d.line₂.intercept), h]
          · linarith [min_le_left (d.line₁.slope * q 0 + d.line₁.intercept)
              (d.line₂.slope * q 0 + d.line₂.intercept), h]
        · exfalso; rcases hqd with h | h
          · linarith [le_max_left (d.line₁.slope * q 0 + d.line₁.intercept)
              (d.line₂.slope * q 0 + d.line₂.intercept), h]
          · linarith [min_le_right (d.line₁.slope * q 0 + d.line₁.intercept)
              (d.line₂.slope * q 0 + d.line₂.intercept), h]
        · right; exact le_min (by linarith) (by linarith)
  have hmid_props : ∀ {f h i : ℕ}, f < D.faces.size → h ∈ D.faces[f]! → i < Ls.length →
      (D.hedges[h]!).supp = .arrLine i →
      (getLine Ls i).toLine2D.eval (D.hedges[h]!).midPt = 0 ∧
      ∀ j < Ls.length, j ≠ i →
        lineSat (faceSign f j) (getLine Ls j).toLine2D (D.hedges[h]!).midPt := by
    intro f h i hf hh hi hsu
    have hfv := hV.face_valid f hf
    refine ⟨?_, fun j hj hjne ↦ hfv.edge_facet h hh (.arrLine j) hj
      (by rw [hsu]; intro h1; cases h1; exact hjne rfl)⟩
    have hg := hfv.edge_geom h hh; rw [hsu] at hg; simp only [EdgeSupport.toLine_arrLine] at hg
    have hmc : (D.hedges[h]!).midPt =
        (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hmc, Line2D.eval_affine_comb, hg.2.1, hg.2.2.1]; ring
  -- Soundness of clipped face and edge regions!
  let Hit (f : ℕ) : Prop :=
    f < D.faces.size ∧ ∃ q ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q
  let SoundAcc (acc : PlanarRegionData ℝ) : Prop :=
    ∀ p ∈ acc.toSet, p ∈ T.toSet ∧ ∀ d ∈ H, p ∈ d.toSet
  let FaceEmitted (f : ℕ) (acc : PlanarRegionData ℝ) : Prop :=
    ∀ p ∈ T.toSet, (∀ j < Ls.length, lineSatClosed (faceSign f j) (getLine Ls j).toLine2D p) →
      hourArr[f]! ≥ H.length → p ∈ acc.toSet
  let EdgeEmitted (f h : ℕ) (acc : PlanarRegionData ℝ) : Prop :=
    ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
      ∀ p ∈ T.toSet, (getLine Ls i).toLine2D.eval p = 0 →
      (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) →
      (∀ d ∈ H, p ∈ d.toSet) → p ∈ acc.toSet
  have hface_sound : ∀ f < D.faces.size, hourArr[f]! ≥ H.length →
      ∀ p ∈ (slabHPs ++ (faceToRegionM LsArr D f).eval realGeomOracle).toSet,
        p ∈ T.toSet ∧ ∀ d ∈ H, p ∈ d.toSet := by
    intro f hf hge p hp
    have h1 : p ∈ slabHPs.toSet ∧ p ∈ ((faceToRegionM LsArr D f).eval realGeomOracle).toSet := by
      simp only [mem_convexRegionData_toSet, List.mem_append] at hp ⊢
      exact ⟨fun x hx ↦ hp x (Or.inl hx), fun x hx ↦ hp x (Or.inr hx)⟩
    rw [hSHP] at h1
    refine ⟨h1.1, ?_⟩
    have hcl := (eval_faceToRegionM hV hf p).1 h1.2
    obtain ⟨q0, hq0⟩ := (hV.face_valid f hf).open_nonempty
    have hcnt0 := (exactCounts_eq_any_open hV rfl hH_lines hf hq0).2
    rw [hcnt f hf, hcnt0] at hge
    have hq0L : ∀ i < Ls.length, lineSat (faceSign f i) (getLine Ls i).toLine2D q0 := fun i hi ↦
      hq0 (.arrLine i) hi
    have hmono := (pointCountsClosed_mono_of_cellClosed hH_lines hq0L hcl).2
    exact (hhour_all p).1 (hge.trans hmono)
  have hedge_sound : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length,
      (D.hedges[h]!).supp = .arrLine i → edgeQual[h]! = true →
      ∀ p ∈ (slabHPs ++ (edgeToRegionM LsArr D i h).eval realGeomOracle).toSet,
        p ∈ T.toSet ∧ ∀ d ∈ H, p ∈ d.toSet := by
    intro f hf h hh i hi hsu heqT p hp
    have h1 : p ∈ slabHPs.toSet ∧ p ∈ ((edgeToRegionM LsArr D i h).eval realGeomOracle).toSet := by
      simp only [mem_convexRegionData_toSet, List.mem_append] at hp ⊢
      exact ⟨fun x hx ↦ hp x (Or.inl hx), fun x hx ↦ hp x (Or.inr hx)⟩
    rw [hSHP] at h1
    refine ⟨h1.1, fun d hd ↦ ?_⟩
    obtain ⟨hp_on, hp_cl⟩ := eval_edgeToRegionM_sound hV hf hh hi hsu h1.2
    obtain ⟨hm_on, hm_sat⟩ := hmid_props hf hh hi hsu
    exact hhour_edge_mono hd hi hm_on hp_on hm_sat hp_cl
      ((hhour_all _).1 ((heq_ok f hf h hh i hi hsu).1 heqT) d hd)
  -- Crossing an edge whose open segment meets `T.toOpenSet` hits the twin face's open cell!
  have htwin_hit : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ hTw,
      (D.hedges[h]!).twin = some hTw →
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧
        ((1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt) ∈ T.toOpenSet) →
      Hit (D.hedges[hTw]!).face := by
    intro f hf h hh hTw htw ⟨t, ht0, ht1, hrT⟩
    have hts := hV.twin_symm f hf h hh
    cases hsu : (D.hedges[h]!).supp with
    | boxLeft | boxRight | boxBottom | boxTop => rw [hsu] at hts; rw [hts] at htw; cases htw
    | arrLine i =>
      rw [hsu] at hts
      obtain ⟨hTw', htw', _, hg_lt, hhTw_mem, _, horig', hdst', hsupp', _, _, _⟩ := hts
      rw [htw'] at htw; cases htw
      set g := (D.hedges[hTw]!).face
      have hgv := hV.face_valid g hg_lt
      obtain ⟨qG, hqG⟩ := hgv.open_nonempty
      set r := (1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt
      have hr_cl : cellClosed Ls Ls.length D.xm D.ym (faceSign g) r := by
        intro s hs
        have hgE := hgv.edge_geom hTw hhTw_mem
        have hr_eq : r = (1 - (1 - t)) • (D.hedges[hTw]!).origPt +
            (1 - t) • (D.hedges[hTw]!).dstPt := by
          rw [horig', hdst']; apply pt_ext <;> simp [r] <;> ring
        rw [hr_eq, lineSatClosed_iff_eval, Line2D.eval_affine_comb]
        have h1 := hgE.2.2.2.1 s hs; have h2 := hgE.2.2.2.2 s hs
        rw [lineSatClosed_iff_eval] at h1 h2; split_ifs at h1 h2 ⊢ <;> nlinarith
      obtain ⟨δ, hδ, hball⟩ := slabOpen_ball hrT
      set M : ℝ := |qG 0 - r 0| + |qG 1 - r 1| + 1
      have hM : 0 < M := by positivity
      set ε : ℝ := min (1 / 2) (δ / (2 * M))
      have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set r' := (1 - ε) • r + ε • qG
      refine ⟨hg_lt, r', hball r' ?_ ?_, fun s hs ↦ ?_⟩
      · have h0 : r' 0 - r 0 = ε * (qG 0 - r 0) := by
          simp only [r', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h0, abs_mul, abs_of_pos hε0]
        have hεb : ε ≤ δ / (2 * M) := min_le_right _ _
        have h1 : |qG 0 - r 0| ≤ M := by dsimp [M]; linarith [abs_nonneg (qG 1 - r 1)]
        calc ε * |qG 0 - r 0| ≤ (δ / (2 * M)) * M := by nlinarith
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := by linarith
      · have h1 : r' 1 - r 1 = ε * (qG 1 - r 1) := by
          simp only [r', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [h1, abs_mul, abs_of_pos hε0]
        have hεb : ε ≤ δ / (2 * M) := min_le_right _ _
        have h2 : |qG 1 - r 1| ≤ M := by dsimp [M]; linarith [abs_nonneg (qG 0 - r 0)]
        calc ε * |qG 1 - r 1| ≤ (δ / (2 * M)) * M := by nlinarith
          _ = δ / 2 := by field_simp [hM.ne']
          _ < δ := by linarith
      · rw [lineSat_iff_eval, Line2D.eval_affine_comb]
        have h1 := hr_cl s hs; have h2 := hqG s hs
        rw [lineSatClosed_iff_eval] at h1; rw [lineSat_iff_eval] at h2
        split_ifs at h1 h2 ⊢ <;> nlinarith
  -- Step 1: induction on `bfsSlabScanM`.
  have hscan : ∀ (f : ℕ) (hf : f < D.faces.size) (hs : List ℕ) (hsub : ∀ h ∈ hs, h ∈ D.faces[f]!)
      (vis : Array ℕ) (q proc : List ℕ) (acc : PlanarRegionData ℝ),
      vis.size = D.faces.size → (∀ g < D.faces.size, vis[g]! ≤ stamp) →
      q.Nodup → (∀ g ∈ q, g ∉ proc) →
      (∀ g < D.faces.size, vis[g]! = stamp ↔ g ∈ q ∨ g ∈ proc) →
      (∀ g ∈ q, Hit g) → SoundAcc acc →
      let out := (bfsSlabScanM LsArr D edgeQual T slabHPs stamp hs vis q acc).eval realGeomOracle
      out.1.size = D.faces.size ∧
      (∀ g < D.faces.size, out.1[g]! ≤ stamp) ∧
      (∀ g < D.faces.size, vis[g]! = stamp → out.1[g]! = stamp) ∧
      out.2.1.Nodup ∧ (∀ g ∈ out.2.1, g ∉ proc) ∧
      (∀ g < D.faces.size, out.1[g]! = stamp ↔ g ∈ out.2.1 ∨ g ∈ proc) ∧
      (∀ g ∈ out.2.1, Hit g) ∧
      (∀ h ∈ hs, ∀ hTw, (D.hedges[h]!).twin = some hTw →
        (∃ t : ℝ, 0 < t ∧ t < 1 ∧
          ((1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt) ∈ T.toOpenSet) →
        out.1[(D.hedges[hTw]!).face]! = stamp) ∧
      SoundAcc out.2.2 ∧ acc.toSet ⊆ out.2.2.toSet ∧
      (∀ h ∈ hs, EdgeEmitted f h out.2.2) ∧
      (bfsSlabScanM LsArr D edgeQual T slabHPs stamp hs vis q acc).countQueries realGeomOracle ≤
        71 * hs.length := by
    intro f hf hs
    induction hs with
    | nil =>
      intro _ vis q proc acc hsz hle hqnd hqdisj hviff hqhit hacc
      simp only [bfsSlabScanM, eval_pure, countQueries_pure, List.length_nil, mul_zero]
      exact ⟨hsz, hle, fun _ _ h ↦ h, hqnd, hqdisj, hviff, hqhit, (fun _ h ↦ by cases h),
        hacc, subset_rfl, (fun _ h ↦ by cases h), le_rfl⟩
    | cons h rest ih =>
      intro hsub vis q proc acc hsz hle hqnd hqdisj hviff hqhit hacc
      have hh : h ∈ D.faces[f]! := hsub h List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem h hx)
      -- Analyze `bfsSlabEmitEdgeM` on `h`.
      have hemit : let acc1 := (bfsSlabEmitEdgeM LsArr D edgeQual slabHPs h acc).eval realGeomOracle
          SoundAcc acc1 ∧ acc.toSet ⊆ acc1.toSet ∧ EdgeEmitted f h acc1 ∧
          (bfsSlabEmitEdgeM LsArr D edgeQual slabHPs h acc).countQueries realGeomOracle ≤ 18 := by
        simp only [bfsSlabEmitEdgeM]
        cases hsu : (D.hedges[h]!).supp with
        | boxLeft | boxRight | boxBottom | boxTop =>
          dsimp only
          simp only [eval_pure, countQueries_pure]
          exact ⟨hacc, subset_rfl, (fun i _ hsu' ↦ by rw [hsu] at hsu'; cases hsu'), by omega⟩
        | arrLine i =>
          dsimp only
          have hi : i < Ls.length := by
            have := ((hV.face_valid f hf).supp_valid h hh).1; rw [hsu] at this; exact this
          by_cases hq : edgeQual[h]! = true
          · simp only [hq, ↓reduceIte, eval_bind, eval_pure, countQueries_bind, countQueries_pure]
            have hqE := countQueries_edgeToRegionM_le LsArr D i h
            refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun i' hi' hsu' p hpT hp_on hp_sat hpH ↦ ?_,
              by omega⟩
            · simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp] at hp
              rcases hp with hp1 | hp2
              · exact hedge_sound f hf h hh i hi hsu hq p hp1
              · exact hacc p (mem_planarRegionData_toSet.2 hp2)
            · simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp] at hp ⊢
              exact Or.inr hp
            · obtain rfl : i' = i := by rw [hsu] at hsu'; exact (EdgeSupport.arrLine.inj hsu').symm
              simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp]
              left
              simp only [mem_convexRegionData_toSet, List.mem_append]
              intro hp1 hmem; rcases hmem with h1 | h2
              · exact (mem_convexRegionData_toSet.1 (hSHP.symm ▸ hpT)) hp1 h1
              · exact (mem_convexRegionData_toSet.1
                  (eval_edgeToRegionM_complete hV hf hh hi hsu hp_on hp_sat)) hp1 h2
          · have hqf : edgeQual[h]! = false := Bool.eq_false_iff.2 hq
            simp only [hqf, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
            refine ⟨hacc, subset_rfl, fun i' hi' hsu' p _ hp_on hp_sat hpH ↦ ?_, by omega⟩
            obtain rfl : i' = i := by rw [hsu] at hsu'; exact (EdgeSupport.arrLine.inj hsu').symm
            exfalso; apply hq; rw [heq_ok f hf h hh i' hi' hsu, hhour_all]
            obtain ⟨hm_on, hm_sat⟩ := hmid_props hf hh hi' hsu
            intro d hd
            exact hhour_edge_mono hd hi' hp_on hm_on hp_sat
              (fun j hj ↦ if hji : j = i' then by
                subst hji; rw [lineSatClosed_iff_eval, hm_on]; split_ifs <;> linarith
              else by
                have hs := hm_sat j hj hji; rw [lineSat_iff_eval] at hs; rw [lineSatClosed_iff_eval]
                split_ifs at hs ⊢ <;> linarith) (hpH d hd)
      -- Analyze `bfsSlabVisitTwinM` on `h`.
      have hvis_step :
          let vq1 := (bfsSlabVisitTwinM D T stamp h vis q).eval realGeomOracle
          vq1.1.size = D.faces.size ∧ (∀ g < D.faces.size, vq1.1[g]! ≤ stamp) ∧
          (∀ g < D.faces.size, vis[g]! = stamp → vq1.1[g]! = stamp) ∧
          vq1.2.Nodup ∧ (∀ g ∈ vq1.2, g ∉ proc) ∧
          (∀ g < D.faces.size, vq1.1[g]! = stamp ↔ g ∈ vq1.2 ∨ g ∈ proc) ∧
          (∀ g ∈ vq1.2, Hit g) ∧
          (∀ hTw, (D.hedges[h]!).twin = some hTw →
            (∃ t : ℝ, 0 < t ∧ t < 1 ∧
              ((1 - t) • (D.hedges[h]!).origPt + t • (D.hedges[h]!).dstPt) ∈ T.toOpenSet) →
            vq1.1[(D.hedges[hTw]!).face]! = stamp) ∧
          (bfsSlabVisitTwinM D T stamp h vis q).countQueries realGeomOracle ≤ 52 := by
        simp only [bfsSlabVisitTwinM]
        cases htw : (D.hedges[h]!).twin with
        | none =>
          dsimp only
          simp only [eval_pure, countQueries_pure]
          exact ⟨hsz, hle, fun _ _ h1 ↦ h1, hqnd, hqdisj, hviff, hqhit,
            (fun _ h1 ↦ by cases h1), by omega⟩
        | some hTw =>
          dsimp only
          set g := (D.hedges[hTw]!).face
          by_cases hst : vis[g]! = stamp
          · simp only [hst, beq_self_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
            exact ⟨hsz, hle, fun _ _ h1 ↦ h1, hqnd, hqdisj, hviff, hqhit,
              fun hTw' htw' _ ↦ by cases htw'; exact hst, by omega⟩
          · simp only [beq_iff_eq, hst, ↓reduceIte, eval_bind, countQueries_bind]
            obtain ⟨hok_iff, hqSeg⟩ := eval_segMeetsSlabOpenM D.hedges[h]! T
            by_cases hok : (segMeetsSlabOpenM D.hedges[h]! T).eval realGeomOracle = true
            · simp only [hok, ↓reduceIte, eval_pure, countQueries_pure]
              have hhit_g : Hit g := htwin_hit f hf h hh hTw htw (hok_iff.1 hok)
              have hg_not_qp : g ∉ q ∧ g ∉ proc := by
                have := (hviff g hhit_g.1).not.1 hst; push Not at this; exact this
              refine ⟨(array_size_set! _ _ _).trans hsz, fun x hx ↦ ?_, fun x hx hxs ↦ ?_,
                List.nodup_cons.2 ⟨hg_not_qp.1, hqnd⟩, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
                fun hTw' htw' _ ↦ ?_, by omega⟩
              · by_cases hxg : x = g
                · subst hxg; rw [array_getElem!_set!_self vis (hsz.symm ▸ hhit_g.1) stamp]
                · rw [array_getElem!_set!_ne vis hxg]; exact hle x hx
              · by_cases hxg : x = g
                · subst hxg; exact array_getElem!_set!_self vis (hsz.symm ▸ hhit_g.1) stamp
                · rw [array_getElem!_set!_ne vis hxg]; exact hxs
              · rcases List.mem_cons.1 hx with rfl | hm
                · exact hg_not_qp.2
                · exact hqdisj x hm
              · by_cases hxg : x = g
                · subst hxg
                  rw [array_getElem!_set!_self vis (hsz.symm ▸ hhit_g.1) stamp]
                  exact ⟨fun _ ↦ Or.inl List.mem_cons_self, fun _ ↦ rfl⟩
                · rw [array_getElem!_set!_ne vis hxg, hviff x hx, List.mem_cons]
                  exact ⟨fun h1 ↦ h1.elim (Or.inl ∘ Or.inr) Or.inr,
                    fun h1 ↦ h1.elim (fun h2 ↦ h2.elim (fun he ↦ absurd he hxg) Or.inl) Or.inr⟩
              · rcases List.mem_cons.1 hx with rfl | hm
                · exact hhit_g
                · exact hqhit x hm
              · cases htw'
                exact array_getElem!_set!_self vis (hsz.symm ▸ hhit_g.1) stamp
            · have hokf : (segMeetsSlabOpenM D.hedges[h]! T).eval realGeomOracle = false :=
                Bool.eq_false_iff.2 hok
              simp only [hokf, Bool.false_eq_true, ↓reduceIte, eval_pure, countQueries_pure]
              refine ⟨hsz, hle, fun _ _ h1 ↦ h1, hqnd, hqdisj, hviff, hqhit,
                fun hTw' htw' hex ↦ absurd (hok_iff.2 hex) hok, by omega⟩
      obtain ⟨hacc1, hsub1, hem1, hq1⟩ := hemit
      obtain ⟨hsz1, hle1, hmon1, hqnd1, hqdisj1, hviff1, hqhit1, htw1, hq2⟩ := hvis_step
      set acc1 := (bfsSlabEmitEdgeM LsArr D edgeQual slabHPs h acc).eval realGeomOracle
      set vq1 := (bfsSlabVisitTwinM D T stamp h vis q).eval realGeomOracle
      obtain ⟨hsz2, hle2, hmon2, hqnd2, hqdisj2, hviff2, hqhit2, htw2, hacc2, hsub2, hem2, hqR⟩ :=
        ih hrest vq1.1 vq1.2 proc acc1 hsz1 hle1 hqnd1 hqdisj1 hviff1 hqhit1 hacc1
      simp only [bfsSlabScanM, eval_bind, countQueries_bind, countQueries_gTick, List.length_cons]
      refine ⟨hsz2, hle2, fun g hg hst ↦ hmon2 g hg (hmon1 g hg hst), hqnd2, hqdisj2, hviff2,
        hqhit2, fun h' hh' hTw htw' hex ↦ ?_, hacc2, hsub1.trans hsub2, fun h' hh' ↦ ?_,
        by dsimp only [acc1, vq1] at hqR; omega⟩
      · rcases List.mem_cons.1 hh' with rfl | hm
        · exact hmon2 _ (htwin_hit f hf h' hh hTw htw' hex).1 (htw1 hTw htw' hex)
        · exact htw2 h' hm hTw htw' hex
      · rcases List.mem_cons.1 hh' with rfl | hm
        · intro i hi hsu p hpT hp_on hp_sat hpH
          exact hsub2 (hem1 i hi hsu p hpT hp_on hp_sat hpH)
        · exact hem2 h' hm
  -- Step 2: induction on `bfsSlabLoopM` returning the exact list `procAdd` of newly processed
  -- faces.
  have hloop : ∀ (fuel : ℕ) (vis : Array ℕ) (q proc : List ℕ) (acc : PlanarRegionData ℝ),
      vis.size = D.faces.size → (∀ g < D.faces.size, vis[g]! ≤ stamp) →
      q.Nodup → proc.Nodup → (∀ g ∈ q, g ∉ proc) →
      (∀ g < D.faces.size, vis[g]! = stamp ↔ g ∈ q ∨ g ∈ proc) →
      (∀ g ∈ q, Hit g) → (∀ g ∈ proc, Hit g) →
      (∀ g ∈ proc, ∀ g', SlabDualAdj D T g g' → vis[g']! = stamp) →
      SoundAcc acc →
      (∀ g ∈ proc, FaceEmitted g acc ∧ ∀ h ∈ D.faces[g]!, EdgeEmitted g h acc) →
      D.faces.size - proc.length ≤ fuel →
      let out := (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp fuel
        vis q acc).eval realGeomOracle
      ∃ procAdd : List ℕ,
        out.1.size = D.faces.size ∧
        (∀ g < D.faces.size, out.1[g]! ≤ stamp) ∧
        (∀ g < D.faces.size, vis[g]! = stamp → out.1[g]! = stamp) ∧
        procAdd.Nodup ∧ (∀ g ∈ procAdd, g ∉ proc ∧ Hit g) ∧
        (∀ g < D.faces.size, out.1[g]! = stamp ↔ g ∈ procAdd ∨ g ∈ proc) ∧
        (∀ g ∈ procAdd ++ proc, ∀ g', SlabDualAdj D T g g' → out.1[g']! = stamp) ∧
        SoundAcc out.2 ∧
        (∀ g ∈ procAdd ++ proc, FaceEmitted g out.2 ∧ ∀ h ∈ D.faces[g]!, EdgeEmitted g h out.2) ∧
        (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp fuel
          vis q acc).countQueries realGeomOracle ≤
          75 * (procAdd.map fun g ↦ (D.faces[g]!).length).sum := by
    intro fuel
    induction fuel with
    | zero =>
      intro vis q proc acc hsz hle hqnd hpnd hqdisj hviff hqhit hphit hclosed hacc hdone hfuel
      have hq_nil : q = [] := by
        cases q with
        | nil => rfl
        | cons f _ =>
          have hsub : (f :: proc).toFinset ⊆ Finset.range D.faces.size := fun g hg ↦ by
            simp only [List.mem_toFinset, List.mem_cons] at hg
            exact Finset.mem_range.2 (hg.elim (fun h1 ↦ h1 ▸ (hqhit f List.mem_cons_self).1)
              (fun h2 ↦ (hphit g h2).1))
          have hnd : (f :: proc).Nodup := List.nodup_cons.2 ⟨hqdisj f List.mem_cons_self, hpnd⟩
          have hc1 : (f :: proc).toFinset.card = proc.length + 1 := by
            rw [List.toFinset_card_of_nodup hnd, List.length_cons]
          have hc2 := Finset.card_le_card hsub; rw [Finset.card_range] at hc2; omega
      subst hq_nil
      simp only [bfsSlabLoopM, eval_pure, countQueries_pure]
      refine ⟨[], hsz, hle, fun _ _ h ↦ h, List.nodup_nil, (fun _ h ↦ by cases h),
        fun g hg ↦ by simpa using hviff g hg, hclosed, hacc, hdone, by simp⟩
    | succ k ih =>
      intro vis q proc acc hsz hle hqnd hpnd hqdisj hviff hqhit hphit hclosed hacc hdone hfuel
      cases q with
      | nil =>
        simp only [bfsSlabLoopM, eval_pure, countQueries_pure]
        refine ⟨[], hsz, hle, fun _ _ h ↦ h, List.nodup_nil, (fun _ h ↦ by cases h),
          fun g hg ↦ by simpa using hviff g hg, hclosed, hacc, hdone, by simp⟩
      | cons f qRest =>
        obtain ⟨hf_not_qR, hqRnd⟩ := List.nodup_cons.1 hqnd
        have hf_hit : Hit f := hqhit f List.mem_cons_self
        have hf_not_p : f ∉ proc := hqdisj f List.mem_cons_self
        have hp'nd : (f :: proc).Nodup := List.nodup_cons.2 ⟨hf_not_p, hpnd⟩
        have hqR_disj : ∀ g ∈ qRest, g ∉ f :: proc := fun g hg hmem ↦ by
          rcases List.mem_cons.1 hmem with rfl | hm
          · exact hf_not_qR hg
          · exact hqdisj g (List.mem_cons_of_mem f hg) hm
        have hviff_mid : ∀ g < D.faces.size, vis[g]! = stamp ↔ g ∈ qRest ∨ g ∈ f :: proc := by
          intro g hg; rw [hviff g hg]; simp only [List.mem_cons]; tauto
        -- Analyze `bfsSlabEmitFaceM` on `f`.
        have hfemit :
            let acc1 := (bfsSlabEmitFaceM LsArr D hourArr H.length slabHPs f acc).eval
              realGeomOracle
            SoundAcc acc1 ∧ acc.toSet ⊆ acc1.toSet ∧ FaceEmitted f acc1 ∧
            (bfsSlabEmitFaceM LsArr D hourArr H.length slabHPs f acc).countQueries realGeomOracle ≤
              3 * (D.faces[f]!).length := by
          simp only [bfsSlabEmitFaceM]
          by_cases hge : hourArr[f]! ≥ H.length
          · simp only [hge, ↓reduceIte, eval_bind, eval_pure, countQueries_bind, countQueries_pure]
            have hqF := countQueries_faceToRegionM_le LsArr D f
            refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hpT hp_cl _ ↦ ?_, by omega⟩
            · simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp] at hp
              rcases hp with hp1 | hp2
              · exact hface_sound f hf_hit.1 hge p hp1
              · exact hacc p (mem_planarRegionData_toSet.2 hp2)
            · simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp] at hp ⊢
              exact Or.inr hp
            · simp only [mem_planarRegionData_toSet, List.mem_cons, exists_eq_or_imp]
              left
              simp only [mem_convexRegionData_toSet, List.mem_append]
              intro hp1 hmem; rcases hmem with h1 | h2
              · exact (mem_convexRegionData_toSet.1 (hSHP.symm ▸ hpT)) hp1 h1
              · exact (mem_convexRegionData_toSet.1
                  ((eval_faceToRegionM hV hf_hit.1 p).2 hp_cl)) hp1 h2
          · simp only [hge, ↓reduceIte, eval_pure, countQueries_pure]
            exact ⟨hacc, subset_rfl, fun _ _ _ h1 ↦ absurd h1 hge, Nat.zero_le _⟩
        obtain ⟨hacc1, hsub1, hfem1, hqF⟩ := hfemit
        set acc1 := (bfsSlabEmitFaceM LsArr D hourArr H.length slabHPs f acc).eval realGeomOracle
        obtain ⟨hsz1, hle1, hmon1, hq1nd, hq1disj, hviff1, hq1hit, htw1, hacc2, hsub2, hem2, hqS⟩ :=
          hscan f hf_hit.1 D.faces[f]! (fun _ h ↦ h) vis qRest (f :: proc) acc1
            hsz hle hqRnd hqR_disj hviff_mid (fun g hg ↦ hqhit g (List.mem_cons_of_mem f hg)) hacc1
        set out1 := (bfsSlabScanM LsArr D edgeQual T slabHPs stamp D.faces[f]! vis qRest acc1).eval
          realGeomOracle
        have hclosed1 : ∀ g ∈ f :: proc, ∀ g', SlabDualAdj D T g g' → out1.1[g']! = stamp := by
          intro g hg g' hadj
          rcases List.mem_cons.1 hg with rfl | hm
          · obtain ⟨_, _, h, hh, hTw, htw', rfl, t, ht0, ht1, hrT⟩ := hadj
            exact htw1 h hh hTw htw' ⟨t, ht0, ht1, hrT⟩
          · exact hmon1 g' hadj.2.1 (hclosed g hm g' hadj)
        have hdone1 : ∀ g ∈ f :: proc,
            FaceEmitted g out1.2.2 ∧ ∀ h ∈ D.faces[g]!, EdgeEmitted g h out1.2.2 := by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hm
          · exact ⟨fun p hpT hp_cl hge ↦ hsub2 (hfem1 p hpT hp_cl hge), hem2⟩
          · obtain ⟨hF0, hE0⟩ := hdone g hm
            exact ⟨fun p hpT hp_cl hge ↦ hsub2 (hsub1 (hF0 p hpT hp_cl hge)),
              fun h hh i hi hsu p hpT hp_on hp_sat hpH ↦
                hsub2 (hsub1 (hE0 h hh i hi hsu p hpT hp_on hp_sat hpH))⟩
        have hphit1 : ∀ g ∈ f :: proc, Hit g := fun g hg ↦
          (List.mem_cons.1 hg).elim (fun he ↦ he ▸ hf_hit) (hphit g)
        have hfuel1 : D.faces.size - (f :: proc).length ≤ k := by
          simp only [List.length_cons]
          have hsub_p : (f :: proc).toFinset ⊆ Finset.range D.faces.size := fun g hg ↦
            Finset.mem_range.2 (hphit1 g (List.mem_toFinset.1 hg)).1
          have hc := Finset.card_le_card hsub_p
          rw [List.toFinset_card_of_nodup hp'nd, List.length_cons, Finset.card_range] at hc
          omega
        obtain ⟨procAdd', hszF, hleF, hmonF, hpAddNd, hpAddSpec, hviffF, hclosedF, haccF, hdoneF,
            hqRec⟩ := ih out1.1 out1.2.1 (f :: proc) out1.2.2 hsz1 hle1 hq1nd hp'nd hq1disj
          hviff1 hq1hit hphit1 hclosed1 hacc2 hdone1 hfuel1
        have hout1_eq : (bfsSlabScanM LsArr D edgeQual T slabHPs stamp D.faces[f]! vis qRest
            acc1).eval realGeomOracle = (out1.1, out1.2.1, out1.2.2) := rfl
        have hstep_ev : (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp (k + 1)
            vis (f :: qRest) acc).eval realGeomOracle =
            (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp k
              out1.1 out1.2.1 out1.2.2).eval realGeomOracle := by
          simp only [bfsSlabLoopM, eval_bind, acc1, hout1_eq]
        have hstep_q : (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp (k + 1)
            vis (f :: qRest) acc).countQueries realGeomOracle =
            1 + ((bfsSlabEmitFaceM LsArr D hourArr H.length slabHPs f acc).countQueries
              realGeomOracle +
            ((bfsSlabScanM LsArr D edgeQual T slabHPs stamp D.faces[f]! vis qRest
              acc1).countQueries realGeomOracle +
            (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp k
              out1.1 out1.2.1 out1.2.2).countQueries realGeomOracle)) := by
          simp only [bfsSlabLoopM, countQueries_bind, countQueries_gTick, acc1, hout1_eq]
        rw [hstep_ev, hstep_q]
        have hf_not_add' : f ∉ procAdd' := fun hm ↦ (hpAddSpec f hm).1 List.mem_cons_self
        have hf_deg1 : 1 ≤ (D.faces[f]!).length := by
          have := face_cyc_length_ge_two (hV.face_valid f hf_hit.1); omega
        refine ⟨f :: procAdd', hszF, hleF, fun g hg hst ↦ hmonF g hg (hmon1 g hg hst),
          List.nodup_cons.2 ⟨hf_not_add', hpAddNd⟩, fun g hg ↦ ?_, fun g hg ↦ ?_,
          fun g hg ↦ ?_, haccF, fun g hg ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hm
          · exact ⟨hf_not_p, hf_hit⟩
          · exact ⟨fun hp ↦ (hpAddSpec g hm).1 (List.mem_cons_of_mem f hp), (hpAddSpec g hm).2⟩
        · rw [hviffF g hg]; simp only [List.mem_cons]; tauto
        · exact hclosedF g (by simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto)
        · exact hdoneF g (by simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto)
        · simp only [List.map_cons, List.sum_cons]; omega
  -- Step 3: initialize at `fSeed` and close via `slab_dual_connected` + boundary/interior split!
  set vis0 := visStamp.set! fSeed stamp
  have hsz0 : vis0.size = D.faces.size := (array_size_set! _ _ _).trans hvis_sz
  have hle0 : ∀ g < D.faces.size, vis0[g]! ≤ stamp := fun g hg ↦ by
    by_cases hgf : g = fSeed
    · subst hgf; rw [array_getElem!_set!_self visStamp (hvis_sz.symm ▸ hfSeed)]
    · rw [array_getElem!_set!_ne visStamp hgf]; exact (hvis_lt g hg).le
  have hviff0 : ∀ g < D.faces.size, vis0[g]! = stamp ↔ g ∈ [fSeed] ∨ g ∈ ([] : List ℕ) := by
    intro g hg; simp only [List.mem_singleton, List.not_mem_nil, or_false]
    by_cases hgf : g = fSeed
    · subst hgf
      exact ⟨fun _ ↦ rfl, fun _ ↦ array_getElem!_set!_self visStamp (hvis_sz.symm ▸ hfSeed) stamp⟩
    · rw [array_getElem!_set!_ne visStamp hgf]
      exact ⟨fun h1 ↦ absurd h1 (ne_of_lt (hvis_lt g hg)), fun h1 ↦ absurd h1 hgf⟩
  obtain ⟨procAll, hszF, hleF, hmonF, hpNd, hpSpec, hviffF, hclosedF, haccF, hdoneF, hqAll⟩ :=
    hloop D.faces.size vis0 [fSeed] [] [] hsz0 hle0 (List.nodup_singleton fSeed) List.nodup_nil
      (fun _ _ h ↦ by cases h) hviff0
      (fun g hg ↦ by simp only [List.mem_singleton] at hg; subst hg; exact ⟨hfSeed, hfSeed_hit⟩)
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by simp at h) (fun _ h ↦ by cases h) (by simp)
  -- Every face meeting `T.toOpenSet` is in `procAll` by `slab_dual_connected`!
  have hhit_in_proc : ∀ f < D.faces.size,
      (∃ q ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q) → f ∈ procAll := by
    intro f hf ⟨q, hqT, hqO⟩
    obtain ⟨p0, hp0T, hp0O⟩ := hfSeed_hit
    have hpath := slab_dual_connected hV T hfSeed hf hp0T hp0O hqT hqO
    have hst_seed : (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp D.faces.size
        vis0 [fSeed] []).eval realGeomOracle |>.1[fSeed]! = stamp :=
      hmonF fSeed hfSeed (array_getElem!_set!_self visStamp (hvis_sz.symm ▸ hfSeed) stamp)
    have hst_f : (bfsSlabLoopM LsArr D hourArr edgeQual H.length T slabHPs stamp D.faces.size
        vis0 [fSeed] []).eval realGeomOracle |>.1[f]! = stamp := by
      clear hf hqT hqO
      induction hpath with
      | refl => exact hst_seed
      | tail _ hadj ih =>
        have hg_in : _ ∈ procAll := ((hviffF _ hadj.1).1 ih).elim id (fun h ↦ by cases h)
        exact hclosedF _ (List.mem_append_left [] hg_in) _ hadj
    exact ((hviffF f hf).1 hst_f).elim id (fun h ↦ by cases h)
  -- Split `procAll` into interior faces (`cellOpen ⊆ T.toOpenSet`) and boundary faces!
  let isInt : ℕ → Bool := fun f ↦
    decide (∀ q, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q → q ∈ T.toOpenSet)
  let procInt := procAll.filter isInt
  let procBdy := procAll.filter fun f ↦ !isInt f
  have hsum_split : (procAll.map fun f ↦ (D.faces[f]!).length).sum =
      (procInt.map fun f ↦ (D.faces[f]!).length).sum +
      (procBdy.map fun f ↦ (D.faces[f]!).length).sum := by
    suffices ∀ L : List ℕ, (L.map fun f ↦ (D.faces[f]!).length).sum =
        ((L.filter isInt).map fun f ↦ (D.faces[f]!).length).sum +
        ((L.filter fun f ↦ !isInt f).map fun f ↦ (D.faces[f]!).length).sum from this procAll
    intro L; induction L with
    | nil => simp
    | cons x xs ihL =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases isInt x <;> simp <;> omega
  have hbdy_le : (procBdy.map fun f ↦ (D.faces[f]!).length).sum ≤ 40 * Ls.length + 168 := by
    refine slab_boundary_faces_deg_le hV T procBdy (hpNd.filter _) fun f hf ↦ ?_
    obtain ⟨hfP, hnot⟩ := List.mem_filter.1 hf
    have hhit := (hpSpec f hfP).2
    simp only [Bool.not_eq_true', isInt, decide_eq_false_iff_not, not_forall] at hnot
    obtain ⟨q, hqO, hqNT⟩ := hnot
    exact ⟨hhit.1, hhit.2, q, hqNT, hqO⟩
  simp only [bfsSlabM]
  dsimp only [LsArr, vis0] at hszF hleF haccF hdoneF hqAll ⊢
  refine ⟨hszF, hleF, haccF, fun f hf hhit ↦ ?_, procInt, hpNd.filter _, fun f hf ↦ ?_, by omega⟩
  · exact hdoneF f (List.mem_append_left [] (hhit_in_proc f hf hhit))
  · obtain ⟨hfP, hdec⟩ := List.mem_filter.1 hf
    exact ⟨(hpSpec f hfP).2.1, of_decide_eq_true hdec⟩

end Papers.arxiv_2604_23330

end
