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


public import Papers.arxiv_2604_23330.AlgoParamBFS
public import Papers.arxiv_2604_23330.AlgoGeneral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized `O((k² + nk) log(n + k²))` Algorithm (Section 4.3, Theorem 4.3)

Combines the `O(n log n)` bowtie slab decomposition (`bowtieSlabsM`), the `O(k²)` hourglass DCEL
arrangement with enlarged bounding box (`enlargeBBoxForSlabsM`, `buildLineArrDCELWithBBoxM`),
per-slab 1D boundary sweeps (`slabBoundaryRegionsM`), `O(k + log(k + 2))` vertical-walk seed
location (`locateSeedFaceM`), slab-clipped BFS with Zone-Theorem amortization (`bfsSlabM`), and
`O(k² log(n + 2))` vertex filtering (`filterVerticesInSlabsM`) to prove:

* **Theorem 4.3** (`thm_algoParameterized` and `thm_algoParameterized_paper`, `main.tex:458-461`):
  for an arrangement `D` of `n` double-wedges of which `k` are hourglasses, `algoParameterizedM`
  computes the exact intersection `⋂ d ∈ D, d.toSet` in `O((k² + nk) log(n + k²))` geometric
  operations (and `O(n log n)` when `k = 0`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Per-slab processing and multi-slab loop -/

private theorem planarRegionData_append_toSet (r₁ r₂ : PlanarRegionData ℝ) :
    (r₁ ++ r₂).toSet = r₁.toSet ∪ r₂.toSet := by
  ext p
  simp only [mem_planarRegionData_toSet, List.mem_append, Set.mem_union]
  exact ⟨fun ⟨P, hP, hp⟩ ↦ hP.elim (fun h ↦ Or.inl ⟨P, h, hp⟩) (fun h ↦ Or.inr ⟨P, h, hp⟩),
    fun h ↦ h.elim (fun ⟨P, hP, hp⟩ ↦ ⟨P, Or.inl hP, hp⟩) (fun ⟨P, hP, hp⟩ ↦ ⟨P, Or.inr hP, hp⟩)⟩

private def processSlabM {R : Type} [Inhabited R] (Ls : List (LineData R))
    (LsArr : Array (LineData R)) (D : LineArrDCEL R) (H : List (DoubleWedgeData R))
    (hourArr : Array ℕ) (edgeQual : Array Bool) (vx : Array R) (fBot : ℕ)
    (T : BowtieSlab R) (stamp : ℕ) (visStamp : Array ℕ) :
    GeomM R (Array ℕ × PlanarRegionData R) := do
  let bdyRegs ← slabBoundaryRegionsM T H
  let seedOpt ← locateSeedFaceM D Ls vx fBot T
  match seedOpt with
  | none => pure (visStamp, bdyRegs)
  | some fSeed =>
    let sHPs ← slabHPsM T
    let (vis', intRegs) ← bfsSlabM LsArr D hourArr edgeQual H.length T sHPs stamp visStamp fSeed
    pure (vis', bdyRegs ++ intRegs)

private def processSlabsLoopM {R : Type} [Inhabited R] (Ls : List (LineData R))
    (LsArr : Array (LineData R)) (D : LineArrDCEL R) (H : List (DoubleWedgeData R))
    (hourArr : Array ℕ) (edgeQual : Array Bool) (vx : Array R) (fBot : ℕ) :
    List (BowtieSlab R) → ℕ → Array ℕ → PlanarRegionData R → GeomM R (PlanarRegionData R)
  | [], _, _, acc => pure acc
  | T :: rest, stamp, visStamp, acc => do
    gTick
    let (vis', regs) ← processSlabM Ls LsArr D H hourArr edgeQual vx fBot T stamp visStamp
    processSlabsLoopM Ls LsArr D H hourArr edgeQual vx fBot rest (stamp + 1) vis' (regs ++ acc)

private theorem eval_processSlabM {H : List DoubleWedge} {Ls : List NonVerticalLine}
    {allSlabs : List (BowtieSlab ℝ)} {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) (hSB : SlabBBoxValid Ls allSlabs D.xm D.ym)
    {hourArr : Array ℕ} {edgeQual : Array Bool}
    (hH_kind : ∀ h ∈ H, h.kind = .hourglass)
    (hH_lines : ∀ h ∈ H, h.line₁ ∈ Ls ∧ h.line₂ ∈ Ls)
    (hcnt : ∀ f < D.faces.size, hourArr[f]! = exactHourCount H D f)
    (heq_ok : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length,
      (D.hedges[h]!).supp = .arrLine i →
        (edgeQual[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ H.length))
    {vx : Array ℝ} (hsort : ∀ i j, i < j → j < vx.size → vx[i]! ≤ vx[j]!)
    (hvx_cov : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
      (∃ i < vx.size, vx[i]! = (D.hedges[h]!).origX) ∧
      (∃ j < vx.size, vx[j]! = (D.hedges[h]!).dstX))
    {fBot : ℕ} (hfBot : fBot < D.faces.size) (hfBot_sign : ∀ i < Ls.length, faceSign fBot i = true)
    {T : BowtieSlab ℝ} (hT : T ∈ allSlabs)
    {stamp : ℕ} {visStamp : Array ℕ} (hvis_sz : visStamp.size = D.faces.size)
    (hvis_lt : ∀ f < D.faces.size, visStamp[f]! < stamp) :
    let res := (processSlabM (Ls.map NonVerticalLine.toData) (Ls.map NonVerticalLine.toData).toArray
      D (H.map DoubleWedge.toData) hourArr edgeQual vx fBot T stamp visStamp).eval realGeomOracle
    res.1.size = D.faces.size ∧
    (∀ f < D.faces.size, res.1[f]! ≤ stamp) ∧
    (∀ p ∈ res.2.toSet, p ∈ T.toSet ∧ ∀ h ∈ H, p ∈ h.toSet) ∧
    (∀ p ∈ T.toSet, p ∉ T.toOpenSet → (∀ h ∈ H, p ∈ h.toSet) → p ∈ res.2.toSet) ∧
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
      (processSlabM (Ls.map NonVerticalLine.toData) (Ls.map NonVerticalLine.toData).toArray
        D (H.map DoubleWedge.toData) hourArr edgeQual vx fBot T stamp visStamp).countQueries
        realGeomOracle ≤
        75 * (procInt.map fun f ↦ (D.faces[f]!).length).sum +
        4 * ((2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8)) +
        180 * H.length + 3085 * Ls.length + 2 * Nat.clog 2 (vx.size + 1) + 13677 := by
  obtain ⟨hbS, hbC, hqBdy⟩ := eval_slabBoundaryRegionsM T hH_kind
  obtain ⟨hlNone, hlSome, hqLoc⟩ :=
    eval_locateSeedFaceM hV hSB hsort hvx_cov hfBot hfBot_sign hT
  simp only [processSlabM, List.length_map, eval_bind, countQueries_bind]
  cases hseed : (locateSeedFaceM D (Ls.map NonVerticalLine.toData) vx fBot T).eval realGeomOracle
    with
  | none =>
    simp only [eval_pure, countQueries_pure]
    have hemp : T.toOpenSet = ∅ := hlNone hseed
    refine ⟨hvis_sz, fun f hf ↦ (hvis_lt f hf).le, hbS, hbC, fun f _ ⟨q, hqT, _⟩ ↦ ?_,
      [], List.nodup_nil, (fun _ h ↦ by cases h), by simp; omega⟩
    rw [hemp] at hqT; exact False.elim hqT
  | some fSeed =>
    obtain ⟨hfS, hfS_hit⟩ := hlSome fSeed hseed
    obtain ⟨hSHP, hqSHP⟩ := eval_slabHPsM T
    set sHPs := (slabHPsM T).eval realGeomOracle
    obtain ⟨hsz, hle, hiS, hiC, procInt, hpNd, hpSpec, hqBFS⟩ :=
      eval_bfsSlabM hV hH_kind hH_lines hcnt heq_ok hSHP hvis_sz hvis_lt hfS hfS_hit
    simp only [eval_bind, eval_pure, countQueries_bind, countQueries_pure]
    dsimp only [sHPs] at hsz hle hiS hiC hqBFS ⊢
    refine ⟨hsz, hle, fun p hp ↦ ?_, fun p hpT hpNO hpH ↦ ?_, fun f hf hhit ↦ ?_,
      procInt, hpNd, hpSpec, by omega⟩
    · rw [planarRegionData_append_toSet] at hp
      exact hp.elim (hbS p) (hiS p)
    · rw [planarRegionData_append_toSet]
      exact Or.inl (hbC p hpT hpNO hpH)
    · obtain ⟨hFC, hEC⟩ := hiC f hf hhit
      refine ⟨fun p hpT hcl hge ↦ ?_, fun h hh i hi hsu p hpT hpon hsat hpH ↦ ?_⟩
      · rw [planarRegionData_append_toSet]; exact Or.inr (hFC p hpT hcl hge)
      · rw [planarRegionData_append_toSet]; exact Or.inr (hEC h hh i hi hsu p hpT hpon hsat hpH)

private theorem eval_processSlabsLoopM {H : List DoubleWedge} {Ls : List NonVerticalLine}
    {allSlabs : List (BowtieSlab ℝ)} {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) (hSB : SlabBBoxValid Ls allSlabs D.xm D.ym)
    {hourArr : Array ℕ} {edgeQual : Array Bool}
    (hH_kind : ∀ h ∈ H, h.kind = .hourglass)
    (hH_lines : ∀ h ∈ H, h.line₁ ∈ Ls ∧ h.line₂ ∈ Ls)
    (hcnt : ∀ f < D.faces.size, hourArr[f]! = exactHourCount H D f)
    (heq_ok : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!, ∀ i < Ls.length,
      (D.hedges[h]!).supp = .arrLine i →
        (edgeQual[h]! = true ↔ pointHourCountClosed H (D.hedges[h]!).midPt ≥ H.length))
    {vx : Array ℝ} (hsort : ∀ i j, i < j → j < vx.size → vx[i]! ≤ vx[j]!)
    (hvx_cov : ∀ f < D.faces.size, ∀ h ∈ D.faces[f]!,
      (∃ i < vx.size, vx[i]! = (D.hedges[h]!).origX) ∧
      (∃ j < vx.size, vx[j]! = (D.hedges[h]!).dstX))
    {fBot : ℕ} (hfBot : fBot < D.faces.size) (hfBot_sign : ∀ i < Ls.length, faceSign fBot i =
      true) :
    ∀ (slabs : List (BowtieSlab ℝ)),
      (∀ T ∈ slabs, T ∈ allSlabs) →
      slabs.Pairwise (fun T₁ T₂ ↦ Disjoint T₁.toOpenSet T₂.toOpenSet) →
      ∀ (stamp : ℕ) (visStamp : Array ℕ) (acc : PlanarRegionData ℝ),
        visStamp.size = D.faces.size →
        (∀ f < D.faces.size, visStamp[f]! < stamp) →
        let out := (processSlabsLoopM (Ls.map NonVerticalLine.toData)
          (Ls.map NonVerticalLine.toData).toArray D (H.map DoubleWedge.toData) hourArr edgeQual
          vx fBot slabs stamp visStamp acc).eval realGeomOracle
        acc.toSet ⊆ out.toSet ∧
        (∀ p ∈ out.toSet, p ∈ acc.toSet ∨ (∃ T ∈ slabs, p ∈ T.toSet) ∧ ∀ h ∈ H, p ∈ h.toSet) ∧
        (∀ T ∈ slabs, ∀ p ∈ T.toSet, p ∉ T.toOpenSet → (∀ h ∈ H, p ∈ h.toSet) → p ∈ out.toSet) ∧
        (∀ T ∈ slabs, ∀ f < D.faces.size,
          (∃ q ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q) →
          (∀ p ∈ T.toSet,
            (∀ j < Ls.length, lineSatClosed (faceSign f j) (getLine Ls j).toLine2D p) →
            hourArr[f]! ≥ H.length → p ∈ out.toSet) ∧
          (∀ h ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
            ∀ p ∈ T.toSet, (getLine Ls i).toLine2D.eval p = 0 →
            (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) →
            (∀ d ∈ H, p ∈ d.toSet) → p ∈ out.toSet)) ∧
        ∃ procIntAll : List ℕ,
          procIntAll.Nodup ∧
          (∀ f ∈ procIntAll, f < D.faces.size ∧
            ∃ T ∈ slabs, ∀ q, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q → q ∈ T.toOpenSet) ∧
          (processSlabsLoopM (Ls.map NonVerticalLine.toData)
            (Ls.map NonVerticalLine.toData).toArray D (H.map DoubleWedge.toData) hourArr edgeQual
            vx fBot slabs stamp visStamp acc).countQueries realGeomOracle ≤
            75 * (procIntAll.map fun f ↦ (D.faces[f]!).length).sum +
            slabs.length * (4 * ((2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8)) +
              180 * H.length + 3085 * Ls.length + 2 * Nat.clog 2 (vx.size + 1) + 13678) := by
  intro slabs
  induction slabs with
  | nil =>
    intro _ _ stamp visStamp acc _ _
    simp only [processSlabsLoopM, eval_pure, countQueries_pure, List.length_nil, zero_mul]
    refine ⟨subset_rfl, fun p hp ↦ Or.inl hp, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
      [], List.nodup_nil, (fun _ h ↦ by cases h), by simp⟩
  | cons T rest ih =>
    intro hsub hdisj stamp visStamp acc hvis_sz hvis_lt
    have hT_all : T ∈ allSlabs := hsub T List.mem_cons_self
    have hrest_all : ∀ S ∈ rest, S ∈ allSlabs := fun S hS ↦ hsub S (List.mem_cons_of_mem T hS)
    obtain ⟨hT_disj, hrest_disj⟩ := List.pairwise_cons.1 hdisj
    obtain ⟨hsz1, hle1, hS1, hB1, hI1, procT, hpTnd, hpTspec, hq1⟩ :=
      eval_processSlabM hV hSB hH_kind hH_lines hcnt heq_ok hsort hvx_cov hfBot hfBot_sign hT_all
        hvis_sz hvis_lt
    set res1 := (processSlabM (Ls.map NonVerticalLine.toData)
      (Ls.map NonVerticalLine.toData).toArray D (H.map DoubleWedge.toData) hourArr edgeQual vx fBot
      T stamp visStamp).eval realGeomOracle
    obtain ⟨haccR, hSR, hBR, hIR, procR, hpRnd, hpRspec, hqR⟩ :=
      ih hrest_all hrest_disj (stamp + 1) res1.1 (res1.2 ++ acc) hsz1
        (fun f hf ↦ Nat.lt_succ_of_le (hle1 f hf))
    have hdisj_proc : ∀ f ∈ procT, f ∉ procR := by
      intro f hfT hfR
      obtain ⟨hf_lt, hqT⟩ := hpTspec f hfT
      obtain ⟨_, S, hS, hqS⟩ := hpRspec f hfR
      obtain ⟨q, hqO⟩ := (hV.face_valid f hf_lt).open_nonempty
      exact Set.disjoint_left.1 (hT_disj S hS) (hqT q hqO) (hqS q hqO)
    have hnd_all : (procT ++ procR).Nodup := List.nodup_append.2 ⟨hpTnd, hpRnd, fun a ha b hb ↦ by
      rintro rfl; exact hdisj_proc a ha hb⟩
    simp only [processSlabsLoopM, eval_bind, countQueries_bind, countQueries_gTick,
      List.length_cons]
    dsimp only [res1] at haccR hSR hBR hIR hqR ⊢
    refine ⟨fun p hp ↦ haccR (by rw [planarRegionData_append_toSet]; exact Or.inr hp),
      fun p hp ↦ ?_, fun S hS p hpS hpNO hpH ↦ ?_, fun S hS f hf hhit ↦ ?_,
      procT ++ procR, hnd_all, fun f hf ↦ ?_, ?_⟩
    · rcases hSR p hp with h1 | ⟨⟨S, hS, hpS⟩, hpH⟩
      · rw [planarRegionData_append_toSet] at h1
        rcases h1 with hr | ha
        · exact Or.inr ⟨⟨T, List.mem_cons_self, (hS1 p hr).1⟩, (hS1 p hr).2⟩
        · exact Or.inl ha
      · exact Or.inr ⟨⟨S, List.mem_cons_of_mem T hS, hpS⟩, hpH⟩
    · rcases List.mem_cons.1 hS with rfl | hSm
      · exact haccR (by rw [planarRegionData_append_toSet]; exact Or.inl (hB1 p hpS hpNO hpH))
      · exact hBR S hSm p hpS hpNO hpH
    · rcases List.mem_cons.1 hS with rfl | hSm
      · obtain ⟨hFC, hEC⟩ := hI1 f hf hhit
        exact ⟨fun p hpT hcl hge ↦ haccR (by
            rw [planarRegionData_append_toSet]; exact Or.inl (hFC p hpT hcl hge)),
          fun h hh i hi hsu p hpT hpon hsat hpH ↦ haccR (by
            rw [planarRegionData_append_toSet]
            exact Or.inl (hEC h hh i hi hsu p hpT hpon hsat hpH))⟩
      · exact hIR S hSm f hf hhit
    · rcases List.mem_append.1 hf with hfT | hfR
      · obtain ⟨hf_lt, hqT⟩ := hpTspec f hfT
        exact ⟨hf_lt, T, List.mem_cons_self, hqT⟩
      · obtain ⟨hf_lt, S, hS, hqS⟩ := hpRspec f hfR
        exact ⟨hf_lt, S, List.mem_cons_of_mem T hS, hqS⟩
    · rw [List.map_append, List.sum_append]
      set C0 := 4 * ((2 * H.length + 8) * Nat.clog 2 (2 * H.length + 8)) +
        180 * H.length + 3085 * Ls.length + 2 * Nat.clog 2 (vx.size + 1) + 13678
      have hmul : (rest.length + 1) * C0 = rest.length * C0 + C0 := by ring
      omega

/-! ### Part 2: 1D edge completeness witness and amortized face-degree sum -/

private theorem nodup_range_deg_sum_le {D : LineArrDCEL ℝ} {fs : List ℕ} (hnd : fs.Nodup)
    (hlt : ∀ f ∈ fs, f < D.faces.size) :
    (fs.map fun f ↦ (D.faces[f]!).length).sum ≤
      ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length).sum := by
  have hsub : fs.toFinset ⊆ Finset.range D.faces.size := fun f hf ↦
    Finset.mem_range.2 (hlt f (List.mem_toFinset.1 hf))
  have h1 : (fs.map fun f ↦ (D.faces[f]!).length).sum =
      ∑ f ∈ fs.toFinset, (D.faces[f]!).length := (List.sum_toFinset _ hnd).symm
  have h2 : ((List.range D.faces.size).map fun f ↦ (D.faces[f]!).length).sum =
      ∑ f ∈ Finset.range D.faces.size, (D.faces[f]!).length := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset hsub

private theorem edge_slab_face_witness {Ls : List NonVerticalLine} {allSlabs : List (BowtieSlab ℝ)}
    {D : LineArrDCEL ℝ} {faceSign : ℕ → ℕ → Bool}
    (hV : ValidDCEL Ls Ls.length D faceSign) (hSB : SlabBBoxValid Ls allSlabs D.xm D.ym)
    {T : BowtieSlab ℝ} (hT : T ∈ allSlabs) {i : ℕ} (hi : i < Ls.length) {p : Pt}
    (hpT : p ∈ T.toOpenSet) (hp_on : (getLine Ls i).toLine2D.eval p = 0)
    (hp_oth : ∀ j < Ls.length, j ≠ i → (getLine Ls j).toLine2D.eval p ≠ 0) :
    ∃ f < D.faces.size,
      (∃ q' ∈ T.toOpenSet, cellOpen Ls Ls.length D.xm D.ym (faceSign f) q') ∧
      (∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i) ∧
      (∀ j < Ls.length, j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) := by
  let σ : ℕ → Bool := fun j ↦ decide (0 < (getLine Ls j).toLine2D.eval p)
  have hp_sat : ∀ j < Ls.length, j ≠ i → lineSat (σ j) (getLine Ls j).toLine2D p := by
    intro j hj hji
    have hne := hp_oth j hj hji
    simp only [lineSat_iff_eval, σ]
    by_cases hpos : 0 < (getLine Ls j).toLine2D.eval p
    · simp only [hpos, decide_true, ↓reduceIte]
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.1 hpos) hne
  obtain ⟨q, hqT, hqx, hqy, hq_on, hq_sat⟩ :=
    bbox_slab_edgeCell_witness hSB hT hi hpT hp_on hp_sat
  obtain ⟨δ₁, hδ₁, hball⟩ := slabOpen_ball hqT
  have hδ₂ : 0 < D.ym - |q 1| := by linarith
  -- Choose `ε > 0` smaller than `δ₁`, `D.ym - |q 1|`, and `|(Ls[j]).eval q|` for all `j ≠ i`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < δ₁ ∧ ε < D.ym - |q 1| ∧
      ∀ j < Ls.length, j ≠ i → ε < |(getLine Ls j).toLine2D.eval q| := by
    have haux : ∀ k ≤ Ls.length, ∃ ε : ℝ, 0 < ε ∧ ε < δ₁ ∧ ε < D.ym - |q 1| ∧
        ∀ j < k, j ≠ i → ε < |(getLine Ls j).toLine2D.eval q| := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨min δ₁ (D.ym - |q 1|) / 2, half_pos (lt_min hδ₁ hδ₂),
          by linarith [min_le_left δ₁ (D.ym - |q 1|), lt_min hδ₁ hδ₂],
          by linarith [min_le_right δ₁ (D.ym - |q 1|), lt_min hδ₁ hδ₂],
          fun j hj _ ↦ by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨ε, hε0, hε1, hε2, hεk⟩ := ih (by omega)
        by_cases hki : k = i
        · refine ⟨ε, hε0, hε1, hε2, fun j hj hji ↦ ?_⟩
          exact hεk j (by omega) hji
        · have hne : (getLine Ls k).toLine2D.eval q ≠ 0 := by
            have hs := hq_sat k (by omega) hki
            rw [lineSat_iff_eval] at hs; split_ifs at hs <;> linarith
          have habs : 0 < |(getLine Ls k).toLine2D.eval q| := abs_pos.2 hne
          refine ⟨min ε (|(getLine Ls k).toLine2D.eval q| / 2), lt_min hε0 (half_pos habs),
            lt_of_le_of_lt (min_le_left _ _) hε1, lt_of_le_of_lt (min_le_left _ _) hε2,
            fun j hj hji ↦ ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          · exact lt_of_le_of_lt (min_le_left _ _) (hεk j (by omega) hji)
    exact haux Ls.length le_rfl
  obtain ⟨ε, hε0, hε1, hε2, hε_oth⟩ := hex_eps
  set q' : Pt := mkPt (q 0) (q 1 - ε)
  have hq'T : q' ∈ T.toOpenSet := by
    have h1 : |q' 0 - q 0| < δ₁ := by simp [q', hδ₁]
    have h2 : |q' 1 - q 1| < δ₁ := by
      have : q' 1 - q 1 = -ε := by simp only [q', mkPt_one]; ring
      rw [this, abs_neg, abs_of_pos hε0]; exact hε1
    exact hball q' h1 h2
  have hq'y : |q' 1| < D.ym := by
    simp only [q', mkPt_one]
    have htr : |q 1 - ε| ≤ |q 1| + |ε| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (q 1) (-ε)
    rw [abs_of_pos hε0] at htr; linarith
  have hev_shift : ∀ j, (getLine Ls j).toLine2D.eval q' = (getLine Ls j).toLine2D.eval q + ε := by
    intro j
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, q', mkPt_zero, mkPt_one]; ring
  have hq'_i : (getLine Ls i).toLine2D.eval q' = ε := by rw [hev_shift, hq_on, zero_add]
  have hq'_oth : ∀ j < Ls.length, j ≠ i → lineSat (σ j) (getLine Ls j).toLine2D q' := by
    intro j hj hji
    have hs := hq_sat j hj hji
    have hlt := hε_oth j hj hji
    rw [lineSat_iff_eval] at hs ⊢; rw [hev_shift]
    cases hbj : σ j
    · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [abs_of_neg hs] at hlt; linarith
    · simp only [hbj, ↓reduceIte] at hs ⊢; linarith
  obtain ⟨f, hf, hq'_open⟩ := hV.faces_cover q'
    (by simp only [q', mkPt_zero]; linarith [(abs_lt.1 hqx).1])
    (by simp only [q', mkPt_zero]; linarith [(abs_lt.1 hqx).2])
    (by linarith [(abs_lt.1 hq'y).1]) (by linarith [(abs_lt.1 hq'y).2])
    (fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; rw [hq'_i]; exact hε0.ne'
      · have hs := hq'_oth j hj hji; rw [lineSat_iff_eval] at hs; split_ifs at hs <;> linarith)
  have hfs_eq : ∀ j < Ls.length, j ≠ i → faceSign f j = σ j := by
    intro j hj hji
    have h1 := hq'_open (.arrLine j) hj
    have h2 := hq'_oth j hj hji
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine, lineSat_iff_eval] at h1 h2
    cases hb1 : faceSign f j <;> cases hb2 : σ j <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · rfl
    · linarith
    · linarith
    · rfl
  have hq_facet : ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i := by
    refine (hV.face_valid f hf).facet_covered (.arrLine i) hi ⟨q, hq_on, fun s hs hne ↦ ?_⟩
    cases s with
    | boxLeft =>
      simp only [lineSat_iff_eval, suppSign_boxLeft, EdgeSupport.toLine_boxLeft, Line2D.eval_coords,
        Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, ↓reduceIte, zero_mul, add_zero]
      linarith [(abs_lt.1 hqx).1]
    | boxRight =>
      simp only [lineSat_iff_eval, suppSign_boxRight, EdgeSupport.toLine_boxRight,
        Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
        Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      linarith [(abs_lt.1 hqx).2]
    | boxBottom =>
      simp only [lineSat_iff_eval, suppSign_boxBottom, EdgeSupport.toLine_boxBottom,
        Line2D.eval_coords, Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
        ↓reduceIte, zero_mul, zero_add]
      linarith [(abs_lt.1 hqy).1]
    | boxTop =>
      simp only [lineSat_iff_eval, suppSign_boxTop, EdgeSupport.toLine_boxTop, Line2D.eval_coords,
        Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c, Bool.false_eq_true,
        ↓reduceIte, zero_mul, zero_add]
      linarith [(abs_lt.1 hqy).2]
    | arrLine j =>
      have hji : j ≠ i := fun he ↦ hne (congrArg EdgeSupport.arrLine he)
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine]
      rw [hfs_eq j hs hji]
      exact hq_sat j hs hji
  exact ⟨f, hf, ⟨q', hq'T, hq'_open⟩, hq_facet, fun j hj hji ↦ by
    rw [hfs_eq j hj hji]; exact hp_sat j hj hji⟩

/-! ### Part 3: Parameterized algorithm `algoParameterizedM` and Theorem 4.3 -/

private theorem filter_bowtie_map (Dw : List DoubleWedge) :
    (Dw.map DoubleWedge.toData).filter (fun d ↦ d.kind == .bowtie) =
      (Dw.filter fun d ↦ d.kind == .bowtie).map DoubleWedge.toData := by
  induction Dw with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hk : d.kind <;> simp [hk, ih]

private theorem filter_hourglass_map (Dw : List DoubleWedge) :
    (Dw.map DoubleWedge.toData).filter (fun d ↦ d.kind == .hourglass) =
      (Dw.filter fun d ↦ d.kind == .hourglass).map DoubleWedge.toData := by
  induction Dw with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hk : d.kind <;> simp [hk, ih]

private theorem countBowties_add_countHourglasses (Dw : List DoubleWedge) :
    countBowties Dw + countHourglasses Dw = Dw.length := by
  induction Dw with
  | nil => rfl
  | cons d ds ih =>
    simp only [countBowties_cons, countHourglasses_cons, List.length_cons] at ih ⊢
    cases d.kind <;> simp <;> omega

private theorem clog_mul_pow2_le (k n : ℕ) : Nat.clog 2 (2 ^ k * n) ≤ Nat.clog 2 n + k := by
  refine Nat.clog_le_of_le_pow ?_
  calc 2 ^ k * n ≤ 2 ^ k * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) n)
    _ = 2 ^ (Nat.clog 2 n + k) := by rw [pow_add, mul_comm]

private theorem param_query_arith {n k b m s vrLen vxSz procSum : ℕ}
    {q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℕ}
    (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbn : b + k = n) (hm : m ≤ 2 * k) (hs : s ≤ 16 * b + 8)
    (hvr : vrLen ≤ 2 * (m + 4) ^ 2) (hvx : vxSz ≤ 4 * (m + 4) ^ 2)
    (hproc : procSum ≤ 2 * (m + 4) ^ 2)
    (hq1 : q1 ≤ 360 * (b * Nat.clog 2 b) + 220 * b + 100)
    (hq2 : q2 ≤ 12 * k ^ 2)
    (hq3 : q3 ≤ 9 * m ^ 2 + 20 * m * s + 21 * m + 37 * s + 7)
    (hq4 : q4 ≤ 403 * m ^ 2 + 1651 * m + 2)
    (hq5 : q5 ≤ 30 * (m + 4) ^ 2 + 28 * (m + 3) * k + 13 * k + 4)
    (hq6 : q6 ≤ 32 * (m + 4) ^ 2 + 28 * (m + 3) * k)
    (hq7 : q7 ≤ 86 * (m + 4) ^ 2 + 56 * (m + 3) * k + 1)
    (hq8 : q8 ≤ vrLen * (2 * (Nat.clog 2 (s + 1) + 1) + 7))
    (hq9 : q9 ≤ 4 * (m + 4) ^ 2 * Nat.clog 2 (4 * (m + 4) ^ 2) + 4 * (m + 4) ^ 2)
    (hq10 : q10 ≤ 4 * (m + 4) ^ 2)
    (hq11 : q11 ≤ 75 * procSum + s * (4 * ((2 * k + 8) * Nat.clog 2 (2 * k + 8)) +
      180 * k + 3085 * m + 2 * Nat.clog 2 (vxSz + 1) + 13678)) :
    q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 ≤
      600000 * ((k ^ 2 + n * k + n) * Nat.clog 2 (n + k ^ 2 + 2) + 1) := by
  set L := Nat.clog 2 (n + k ^ 2 + 2)
  have hL1 : 1 ≤ L := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]; exact Nat.clog_mono_right 2 (by omega)
  have hs_le : s ≤ 24 * n := by omega
  have hkn : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  have hn_nk : n ≤ n * k := Nat.le_mul_of_pos_right n hk1
  have hk2L : k ^ 2 ≤ k ^ 2 * L := Nat.le_mul_of_pos_right _ hL1
  have hnkL : n * k ≤ n * k * L := Nat.le_mul_of_pos_right _ hL1
  have hm4_sq : (m + 4) ^ 2 ≤ 36 * k ^ 2 := by
    have h1 : m + 4 ≤ 6 * k := by omega
    calc (m + 4) ^ 2 ≤ (6 * k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 36 * k ^ 2 := by ring
  have hm_sq : m ^ 2 ≤ 4 * k ^ 2 := by
    calc m ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = 4 * k ^ 2 := by ring
  have hmk : (m + 3) * k ≤ 5 * k ^ 2 := by
    calc (m + 3) * k ≤ (5 * k) * k := Nat.mul_le_mul_right k (by omega)
      _ = 5 * k ^ 2 := by ring
  have hms : m * s ≤ 48 * (n * k) := by
    calc m * s ≤ (2 * k) * (24 * n) := Nat.mul_le_mul hm hs_le
      _ = 48 * (n * k) := by ring
  have hclog_B : Nat.clog 2 b ≤ L := Nat.clog_mono_right 2 (by omega)
  have hclog_s : Nat.clog 2 (s + 1) ≤ L + 4 :=
    (Nat.clog_mono_right 2 (show s + 1 ≤ 2 ^ 4 * (n + k ^ 2 + 2) by omega)).trans
      (clog_mul_pow2_le 4 _)
  have hclog_2k : Nat.clog 2 (2 * k + 8) ≤ L + 3 :=
    (Nat.clog_mono_right 2 (show 2 * k + 8 ≤ 2 ^ 3 * (n + k ^ 2 + 2) by omega)).trans
      (clog_mul_pow2_le 3 _)
  have hclog_vx : Nat.clog 2 (vxSz + 1) ≤ L + 8 :=
    (Nat.clog_mono_right 2 (show vxSz + 1 ≤ 2 ^ 8 * (n + k ^ 2 + 2) by omega)).trans
      (clog_mul_pow2_le 8 _)
  have hclog_m4 : Nat.clog 2 (4 * (m + 4) ^ 2) ≤ L + 8 :=
    (Nat.clog_mono_right 2 (show 4 * (m + 4) ^ 2 ≤ 2 ^ 8 * (n + k ^ 2 + 2) by omega)).trans
      (clog_mul_pow2_le 8 _)
  have h1_nk : 1 ≤ n * k := Nat.mul_pos (by omega) hk1
  have h1_k2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk1
  have hb1' : q1 ≤ 680 * (n * k * L) := by
    have hmul : b * Nat.clog 2 b ≤ n * k * L :=
      Nat.mul_le_mul (by omega : b ≤ n * k) hclog_B
    omega
  have hb2' : q2 ≤ 12 * (k ^ 2 * L) := by omega
  have hb3' : q3 ≤ 78 * (k ^ 2 * L) + 1860 * (n * k * L) := by
    rw [mul_assoc] at hq3; omega
  have hb4' : q4 ≤ 4918 * (k ^ 2 * L) := by omega
  have hb5' : q5 ≤ 1237 * (k ^ 2 * L) := by
    rw [mul_assoc] at hq5; omega
  have hb6' : q6 ≤ 1292 * (k ^ 2 * L) := by
    rw [mul_assoc] at hq6; omega
  have hb7' : q7 ≤ 3377 * (k ^ 2 * L) := by
    rw [mul_assoc] at hq7; omega
  have hb8' : q8 ≤ 1368 * (k ^ 2 * L) := by
    have hvr' : vrLen ≤ 72 * k ^ 2 := by omega
    have hq8' : q8 ≤ (72 * k ^ 2) * (2 * L + 17) := hq8.trans (Nat.mul_le_mul hvr' (by omega))
    have hexp : (72 * k ^ 2) * (2 * L + 17) = 144 * (k ^ 2 * L) + 1224 * k ^ 2 := by ring
    omega
  have hb9' : q9 ≤ 1440 * (k ^ 2 * L) := by
    have hmul := Nat.mul_le_mul (show 4 * (m + 4) ^ 2 ≤ 144 * k ^ 2 by omega) hclog_m4
    have hexp : (144 * k ^ 2) * (L + 8) = 144 * (k ^ 2 * L) + 1152 * k ^ 2 := by ring
    omega
  have hb10' : q10 ≤ 144 * (k ^ 2 * L) := by omega
  have hb11' : q11 ≤ 5400 * (k ^ 2 * L) + 487000 * (n * k * L) := by
    have hkL : k ≤ k * L := Nat.le_mul_of_pos_right _ hL1
    have h1_kL : 1 ≤ k * L := Nat.mul_pos hk1 hL1
    have h2k : (2 * k + 8) * Nat.clog 2 (2 * k + 8) ≤ (10 * k) * (L + 3) :=
      Nat.mul_le_mul (by omega) hclog_2k
    have hexp1 : (10 * k) * (L + 3) = 10 * (k * L) + 30 * k := by ring
    have hL_kL : L ≤ k * L := Nat.le_mul_of_pos_left L hk1
    have hper : 4 * ((2 * k + 8) * Nat.clog 2 (2 * k + 8)) + 180 * k + 3085 * m +
        2 * Nat.clog 2 (vxSz + 1) + 13678 ≤ 20250 * (k * L) := by omega
    have hmul := Nat.mul_le_mul hs_le hper
    have hexp2 : (24 * n) * (20250 * (k * L)) = 486000 * (n * k * L) := by ring
    omega
  have hdist : (k ^ 2 + n * k + n) * L = k ^ 2 * L + n * k * L + n * L := by ring
  omega

/-- **Algorithm for Theorem 4.3** (`main.tex:458-461`): given an arrangement `Dw` of `n`
double-wedges of which `k` are hourglasses, computes the exact intersection `⋂ d ∈ Dw, d.toSet`
as a list of closed convex polygonal regions in `O((k² + nk) log(n + k²))` geometric operations
(and `O(n log n)` when `k = 0`). -/
def algoParameterizedM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R)) :
    GeomM R (PlanarRegionData R) := do
  let B := Dw.filter fun d ↦ d.kind == .bowtie
  let H := Dw.filter fun d ↦ d.kind == .hourglass
  if H.isEmpty then
    bowtieIntersectionM B
  else if B.isEmpty then
    algoGeneralCaseM H
  else
    let slabs ← bowtieSlabsM B
    let (Ls, users) ← dedupWedgeLinesM H
    let (xm, ym) ← enlargeBBoxForSlabsM Ls slabs
    let D ← buildLineArrDCELWithBBoxM xm ym Ls
    let (bowArr, hourArr) ← computeFaceCountsM H D users
    let edgeQual ← precomputeEdgeQualM D users hourArr H.length
    let (vRegs, _) ← emitVerticesM H D users bowArr hourArr 0 H.length 0 0
    let vFilt ← filterVerticesInSlabsM slabs.toArray vRegs
    let vx ← collectVertexXsM D
    let fBot ← findBottomFaceM D
    let vis0 := Array.replicate D.faces.size 0
    processSlabsLoopM Ls Ls.toArray D H hourArr edgeQual vx fBot slabs 1 vis0 vFilt

/-- **Theorem 4.3 (`thm:algoParameterized`, `main.tex:458-461`, universal form)**:
for every arrangement `D` of `n = D.length` double-wedges with `k = countHourglasses D` hourglasses,
`algoParameterizedM` computes the exact intersection `⋂ d ∈ D, d.toSet` in at most
`600000 * ((k ^ 2 + n * k + n) * Nat.clog 2 (n + k ^ 2 + 2) + 1)` geometric operations. -/
theorem thm_algoParameterized (D : List DoubleWedge) :
    let out := (algoParameterizedM (D.map DoubleWedge.toData)).eval realGeomOracle
    let n := D.length
    let k := countHourglasses D
    out.toSet = (⋂ d ∈ D, d.toSet) ∧
    (algoParameterizedM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      600000 * ((k ^ 2 + n * k + n) * Nat.clog 2 (n + k ^ 2 + 2) + 1) := by
  set B := D.filter fun d ↦ d.kind == .bowtie
  set H := D.filter fun d ↦ d.kind == .hourglass
  have hB_kind : ∀ d ∈ B, d.kind = .bowtie := fun d hd ↦ by
    have := (List.mem_filter.1 hd).2; simpa using this
  have hH_kind : ∀ d ∈ H, d.kind = .hourglass := fun d hd ↦ by
    have := (List.mem_filter.1 hd).2; simpa using this
  have hBH_sum : B.length + H.length = D.length := countBowties_add_countHourglasses D
  have hmem_BH : ∀ d ∈ D, d ∈ B ∨ d ∈ H := fun d hd ↦ by
    cases hk : d.kind
    · exact Or.inl (List.mem_filter.2 ⟨hd, by simp [hk]⟩)
    · exact Or.inr (List.mem_filter.2 ⟨hd, by simp [hk]⟩)
  have hB_sub : ∀ d ∈ B, d ∈ D := fun d hd ↦ (List.mem_filter.1 hd).1
  have hH_sub : ∀ d ∈ H, d ∈ D := fun d hd ↦ (List.mem_filter.1 hd).1
  have hlog_pos : 1 ≤ Nat.clog 2 (D.length + countHourglasses D ^ 2 + 2) := by
    have h2 : 2 ≤ D.length + countHourglasses D ^ 2 + 2 := by omega
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]; exact Nat.clog_mono_right 2 h2
  have hB_def : D.filter (fun d ↦ d.kind == .bowtie) = B := rfl
  have hH_def : D.filter (fun d ↦ d.kind == .hourglass) = H := rfl
  simp only [algoParameterizedM, filter_bowtie_map, filter_hourglass_map, hB_def, hH_def]
  by_cases hH_nil : H = []
  · have hH_empty : (H.map DoubleWedge.toData).isEmpty = true := by simp [hH_nil]
    simp only [hH_empty, ↓reduceIte]
    have hB_eq : B = D := by
      have hsub := List.filter_eq_self.2 fun d hd ↦ by
        rcases hmem_BH d hd with h1 | h2
        · exact (List.mem_filter.1 h1).2
        · rw [hH_nil] at h2; cases h2
      exact hsub
    obtain ⟨hset, -, -⟩ := eval_bowtieIntersectionM B hB_kind
    have hq := countQueries_bowtieIntersectionM_le B
    have hclog_B : Nat.clog 2 B.length ≤ Nat.clog 2 (D.length + countHourglasses D ^ 2 + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmul : B.length * Nat.clog 2 B.length ≤
        D.length * Nat.clog 2 (D.length + countHourglasses D ^ 2 + 2) :=
      Nat.mul_le_mul (by omega) hclog_B
    refine ⟨by rw [hset, hB_eq], ?_⟩
    set L := Nat.clog 2 (D.length + countHourglasses D ^ 2 + 2)
    have hDn : D.length ≤ D.length * L := Nat.le_mul_of_pos_right _ hlog_pos
    nlinarith
  · have hH_ne : (H.map DoubleWedge.toData).isEmpty = false := by
      simp [List.isEmpty_eq_false_iff, hH_nil]
    simp only [hH_ne, Bool.false_eq_true, ↓reduceIte]
    by_cases hB_nil : B = []
    · have hB_empty : (B.map DoubleWedge.toData).isEmpty = true := by simp [hB_nil]
      simp only [hB_empty, ↓reduceIte]
      have hH_eq : H = D := by
        exact List.filter_eq_self.2 fun d hd ↦ by
          rcases hmem_BH d hd with h1 | h2
          · rw [hB_nil] at h1; cases h1
          · exact (List.mem_filter.1 h2).2
      obtain ⟨hset, -, hq⟩ := thm_algoGeneralCase H
      refine ⟨by rw [hset, hH_eq], ?_⟩
      have hk_eq : countHourglasses D = H.length := rfl
      have hDn : H.length = D.length := by rw [hH_eq]
      set L := Nat.clog 2 (D.length + countHourglasses D ^ 2 + 2)
      have hL1 : 1 ≤ L := hlog_pos
      have h1 : H.length ^ 2 ≤ H.length ^ 2 * L := Nat.le_mul_of_pos_right _ hL1
      have h2 : H.length ≤ H.length * L := Nat.le_mul_of_pos_right _ hL1
      change _ ≤ 600000 * ((countHourglasses D ^ 2 + D.length * countHourglasses D + D.length) * L +
        1)
      rw [hk_eq, ← hDn]; nlinarith
    · have hB_ne : (B.map DoubleWedge.toData).isEmpty = false := by
        simp [List.isEmpty_eq_false_iff, hB_nil]
      simp only [hB_ne, Bool.false_eq_true, ↓reduceIte]
      have hH_pos : 1 ≤ H.length := List.length_pos_iff.2 hH_nil
      have hB_pos : 1 ≤ B.length := List.length_pos_iff.2 hB_nil
      -- Step 1: bowtie slabs.
      obtain ⟨hVslabs, hslabs_len⟩ := eval_bowtieSlabsM B hB_nil
      have hqSlabs := countQueries_bowtieSlabsM_le B
      set slabs := (bowtieSlabsM (B.map DoubleWedge.toData)).eval realGeomOracle
      have hslabs_union : (⋃ T ∈ slabs, T.toSet) = ⋂ d ∈ B, d.toSet := by
        rw [validBowtieSlabs_iUnion_eq hVslabs]
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h ↦ (mem_iInter_bowties_iff hB_nil hB_kind p).2 h.2,
          fun h ↦ ⟨(fun _ h1 ↦ by cases h1), (mem_iInter_bowties_iff hB_nil hB_kind p).1 h⟩⟩
      -- Step 2: deduplicate hourglass lines.
      obtain ⟨⟨Ls, hLs_eq, hDed⟩, hqDed⟩ := eval_dedupWedgeLinesM H
      set dRes := (dedupWedgeLinesM (H.map DoubleWedge.toData)).eval realGeomOracle
      have hdRes_eq : (dedupWedgeLinesM (H.map DoubleWedge.toData)).eval realGeomOracle =
          (Ls.map NonVerticalLine.toData, dRes.2) := Prod.ext hLs_eq rfl
      -- Step 3: enlarged bounding box.
      obtain ⟨hSB, hqBox⟩ := eval_enlargeBBoxForSlabsM Ls slabs
      set box := (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).eval realGeomOracle
      have hbox_eq : (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).eval
          realGeomOracle = (box.1, box.2) := rfl
      -- Step 4: DCEL with enlarged bounding box.
      obtain ⟨⟨faceSign, hV⟩, hDxm, hDym, hqDCEL⟩ :=
        eval_buildLineArrDCELWithBBoxM hDed.nodup hSB.bbox
      set DCEL := (buildLineArrDCELWithBBoxM box.1 box.2
        (Ls.map NonVerticalLine.toData)).eval realGeomOracle
      have hSB_D : SlabBBoxValid Ls slabs DCEL.xm DCEL.ym := by
        rw [hDxm, hDym]; exact hSB
      -- Step 5: face counts.
      obtain ⟨_, _, hcnt, hqCnt⟩ := eval_computeFaceCountsM hDed hV
      set cRes := (computeFaceCountsM (H.map DoubleWedge.toData) DCEL dRes.2).eval realGeomOracle
      have hcRes_eq : (computeFaceCountsM (H.map DoubleWedge.toData) DCEL dRes.2).eval
          realGeomOracle = (cRes.1, cRes.2) := rfl
      -- Step 6: edgeQual precomputation.
      obtain ⟨heq_ok, hqEdge⟩ := eval_precomputeEdgeQualM hDed hV hcnt H.length
      set edgeQual := (precomputeEdgeQualM DCEL dRes.2 cRes.2 H.length).eval realGeomOracle
      -- Step 7: vertices & slab filtering.
      obtain ⟨_, hvSound, hvCov, _, hqVert⟩ :=
        eval_emitVerticesM hDed hV hcnt 0 H.length 0 0
      obtain ⟨hvForm, hvLen⟩ := emitVerticesM_point_form (H.map DoubleWedge.toData) DCEL dRes.2
        cRes.1 cRes.2 0 H.length 0 0
      set vRes := (emitVerticesM (H.map DoubleWedge.toData) DCEL dRes.2 cRes.1 cRes.2
        0 H.length 0 0).eval realGeomOracle
      have hvRes_eq : (emitVerticesM (H.map DoubleWedge.toData) DCEL dRes.2 cRes.1 cRes.2
          0 H.length 0 0).eval realGeomOracle = (vRes.1, vRes.2) := rfl
      obtain ⟨hvFilt_set, hqVFilt⟩ := eval_filterVerticesInSlabsM hVslabs vRes.1 hvForm
      set vFilt := (filterVerticesInSlabsM slabs.toArray vRes.1).eval realGeomOracle
      -- Step 8: sorted vertex x-coords & bottom face.
      obtain ⟨hvx_sz, hvx_sort, hvx_cov, hqVX⟩ := eval_collectVertexXsM hV
      set vx := (collectVertexXsM DCEL).eval realGeomOracle
      obtain ⟨hfBot, hfBot_sign, hqBot⟩ := eval_findBottomFaceM hV
      set fBot := (findBottomFaceM DCEL).eval realGeomOracle
      -- Step 9: multi-slab loop.
      have hH_lines : ∀ h ∈ H, h.line₁ ∈ Ls ∧ h.line₂ ∈ Ls := fun h hh ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hh
        exact hDed.lines_mem j hj hj
      have hvis0_sz : (Array.replicate DCEL.faces.size 0).size = DCEL.faces.size := by simp
      have hvis0_lt : ∀ f < DCEL.faces.size, (Array.replicate DCEL.faces.size 0)[f]! < 1 :=
        fun f hf ↦ by rw [getElem!_pos _ f (by simp [hf])]; simp
      obtain ⟨hlAcc, hlSound, hlBdy, hlInt, procIntAll, hpNd, hpSpec, hqLoop⟩ :=
        eval_processSlabsLoopM hV hSB_D hH_kind hH_lines (fun f hf ↦ (hcnt f hf).2) heq_ok
          hvx_sort hvx_cov hfBot hfBot_sign slabs (fun _ h ↦ h)
          (validBowtieSlabs_open_disjoint hVslabs) 1 (Array.replicate DCEL.faces.size 0) vFilt
          hvis0_sz hvis0_lt
      -- Exact equivalence of `pointHourCountClosed H p ≥ H.length` with `∀ d ∈ H, p ∈ d.toSet`.
      have hcb0 : countBowties H = 0 := by
        simp only [countBowties_eq_filter, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd; simp [hH_kind d hd]
      have hch_len : countHourglasses H = H.length := by
        have hf : H.filter (fun d ↦ d.kind == .hourglass) = H :=
          List.filter_eq_self.2 fun d hd ↦ by simp [hH_kind d hd]
        rw [countHourglasses_eq_filter, hf]
      have hhour_all : ∀ p : Pt, pointHourCountClosed H p ≥ H.length ↔ ∀ d ∈ H, p ∈ d.toSet := by
        intro p
        have h1 := pointCountsClosed_ge_all_iff H p
        rw [hcb0, hch_len] at h1
        exact ⟨fun h ↦ h1.1 ⟨Nat.zero_le _, h⟩, fun h ↦ (h1.2 h).2⟩
      -- Unfold evaluation and query count of the `else` branch.
      have hev_eq :
          (do
            let slabs ← bowtieSlabsM (B.map DoubleWedge.toData)
            let (Ls, users) ← dedupWedgeLinesM (H.map DoubleWedge.toData)
            let (xm, ym) ← enlargeBBoxForSlabsM Ls slabs
            let D ← buildLineArrDCELWithBBoxM xm ym Ls
            let (bowArr, hourArr) ← computeFaceCountsM (H.map DoubleWedge.toData) D users
            let edgeQual ← precomputeEdgeQualM D users hourArr (H.map DoubleWedge.toData).length
            let (vRegs, _) ← emitVerticesM (H.map DoubleWedge.toData) D users bowArr hourArr 0
              (H.map DoubleWedge.toData).length 0 0
            let vFilt ← filterVerticesInSlabsM slabs.toArray vRegs
            let vx ← collectVertexXsM D
            let fBot ← findBottomFaceM D
            let vis0 := Array.replicate D.faces.size 0
            processSlabsLoopM Ls Ls.toArray D (H.map DoubleWedge.toData) hourArr edgeQual vx fBot
              slabs 1 vis0 vFilt).eval realGeomOracle =
          (processSlabsLoopM (Ls.map NonVerticalLine.toData)
            (Ls.map NonVerticalLine.toData).toArray DCEL (H.map DoubleWedge.toData) cRes.2 edgeQual
            vx fBot slabs 1 (Array.replicate DCEL.faces.size 0) vFilt).eval realGeomOracle := by
        simp only [eval_bind, List.length_map, hdRes_eq]
        rfl
      have hq_eq :
          (do
            let slabs ← bowtieSlabsM (B.map DoubleWedge.toData)
            let (Ls, users) ← dedupWedgeLinesM (H.map DoubleWedge.toData)
            let (xm, ym) ← enlargeBBoxForSlabsM Ls slabs
            let D ← buildLineArrDCELWithBBoxM xm ym Ls
            let (bowArr, hourArr) ← computeFaceCountsM (H.map DoubleWedge.toData) D users
            let edgeQual ← precomputeEdgeQualM D users hourArr (H.map DoubleWedge.toData).length
            let (vRegs, _) ← emitVerticesM (H.map DoubleWedge.toData) D users bowArr hourArr 0
              (H.map DoubleWedge.toData).length 0 0
            let vFilt ← filterVerticesInSlabsM slabs.toArray vRegs
            let vx ← collectVertexXsM D
            let fBot ← findBottomFaceM D
            let vis0 := Array.replicate D.faces.size 0
            processSlabsLoopM Ls Ls.toArray D (H.map DoubleWedge.toData) hourArr edgeQual vx fBot
              slabs 1 vis0 vFilt).countQueries realGeomOracle =
          (bowtieSlabsM (B.map DoubleWedge.toData)).countQueries realGeomOracle +
          (dedupWedgeLinesM (H.map DoubleWedge.toData)).countQueries realGeomOracle +
          (enlargeBBoxForSlabsM (Ls.map NonVerticalLine.toData) slabs).countQueries realGeomOracle +
          (buildLineArrDCELWithBBoxM box.1 box.2 (Ls.map NonVerticalLine.toData)).countQueries
            realGeomOracle +
          (computeFaceCountsM (H.map DoubleWedge.toData) DCEL dRes.2).countQueries realGeomOracle +
          (precomputeEdgeQualM DCEL dRes.2 cRes.2 H.length).countQueries realGeomOracle +
          (emitVerticesM (H.map DoubleWedge.toData) DCEL dRes.2 cRes.1 cRes.2
            0 H.length 0 0).countQueries realGeomOracle +
          (filterVerticesInSlabsM slabs.toArray vRes.1).countQueries realGeomOracle +
          (collectVertexXsM DCEL).countQueries realGeomOracle +
          (findBottomFaceM DCEL).countQueries realGeomOracle +
          (processSlabsLoopM (Ls.map NonVerticalLine.toData)
            (Ls.map NonVerticalLine.toData).toArray DCEL (H.map DoubleWedge.toData) cRes.2 edgeQual
            vx fBot slabs 1 (Array.replicate DCEL.faces.size 0) vFilt).countQueries
              realGeomOracle := by
        simp only [countQueries_bind, List.length_map, hdRes_eq]
        dsimp only [slabs, dRes, box, DCEL, cRes, edgeQual, vRes, vFilt, vx, fBot]
        omega
      rw [hev_eq, hq_eq]
      refine ⟨?_, ?_⟩
      · -- Exact point-set equality!
        ext p
        simp only [Set.mem_iInter]
        constructor
        · intro hp d hd
          rcases hlSound p hp with hvF | ⟨⟨T, hT, hpT⟩, hpH⟩
          · rw [hvFilt_set] at hvF
            rcases hmem_BH d hd with hB | hH
            · rw [hslabs_union] at hvF; exact Set.mem_iInter₂.1 hvF.2 d hB
            · exact (hhour_all p).1 (hvSound p hvF.1).2 d hH
          · rcases hmem_BH d hd with hB | hH
            · have hpU : p ∈ ⋃ S ∈ slabs, S.toSet := Set.mem_iUnion₂.2 ⟨T, hT, hpT⟩
              rw [hslabs_union] at hpU; exact Set.mem_iInter₂.1 hpU d hB
            · exact hpH d hH
        · intro hall
          have hpB : p ∈ ⋂ d ∈ B, d.toSet := Set.mem_iInter₂.2 fun d hd ↦ hall d (hB_sub d hd)
          have hpH : ∀ d ∈ H, p ∈ d.toSet := fun d hd ↦ hall d (hH_sub d hd)
          rw [← hslabs_union] at hpB
          obtain ⟨T, hT, hpT⟩ := Set.mem_iUnion₂.1 hpB
          by_cases hpO : p ∈ T.toOpenSet
          · -- Trichotomy on how many lines of `Ls` pass through `p`.
            by_cases h0 : ∀ i < Ls.length, (getLine Ls i).toLine2D.eval p ≠ 0
            · -- 0 lines: 2D open cell!
              let σ : ℕ → Bool := fun i ↦ decide (0 < (getLine Ls i).toLine2D.eval p)
              have hpL : ∀ i < Ls.length, lineSat (σ i) (getLine Ls i).toLine2D p := by
                intro i hi; simp only [lineSat_iff_eval, σ]
                by_cases hpos : 0 < (getLine Ls i).toLine2D.eval p
                · simp only [hpos, decide_true, ↓reduceIte]
                · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact lt_of_le_of_ne (not_lt.1 hpos) (h0 i hi)
              obtain ⟨q, hqT, hqOpen⟩ := bbox_slab_openCell_witness hSB_D hT hpO hpL
              have hq_box := ((cellOpen_iff Ls Ls.length DCEL.xm DCEL.ym σ q).1 hqOpen).1
              have hq_off : ∀ i < Ls.length, (getLine Ls i).toLine2D.eval q ≠ 0 := by
                intro i hi
                have hs := hqOpen (.arrLine i) hi
                simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine, lineSat_iff_eval] at hs
                cases hb : σ i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs <;> linarith
              obtain ⟨f, hf, hqf⟩ := hV.faces_cover q hq_box.1 hq_box.2.1 hq_box.2.2.1 hq_box.2.2.2
                hq_off
              have hfs_eq : ∀ j < Ls.length, faceSign f j = σ j := by
                intro j hj
                have h1 := hqf (.arrLine j) hj; have h2 := hqOpen (.arrLine j) hj
                simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine, lineSat_iff_eval] at h1 h2
                cases hb1 : faceSign f j <;> cases hb2 : σ j <;>
                  simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
                · rfl
                · linarith
                · linarith
                · rfl
              have hp_cl : ∀ j < Ls.length,
                  lineSatClosed (faceSign f j) (getLine Ls j).toLine2D p := by
                intro j hj; rw [hfs_eq j hj]
                have hs := hpL j hj; rw [lineSat_iff_eval] at hs; rw [lineSatClosed_iff_eval]
                split_ifs at hs ⊢ <;> linarith
              have hge : cRes.2[f]! ≥ H.length := by
                rw [(hcnt f hf).2, (exactCounts_eq_any_open hV rfl hH_lines hf hqf).2]
                change pointHourCountClosed H q ≥ H.length
                rw [hhour_all]
                intro d hd
                obtain ⟨hl1, hl2⟩ := hH_lines d hd
                obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.1 hl1
                obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.1 hl2
                rw [← getLine_eq_getElem hi₁] at h1eq; rw [← getLine_eq_getElem hi₂] at h2eq
                have hq1 := hqOpen (.arrLine i₁) hi₁; have hq2 := hqOpen (.arrLine i₂) hi₂
                have hp1 := hpL i₁ hi₁; have hp2 := hpL i₂ hi₂
                simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine, h1eq, h2eq] at hq1 hq2
                rw [h1eq] at hp1; rw [h2eq] at hp2
                have hkd := hH_kind d hd
                have hpd := hpH d hd
                rw [d.mem_toSet_hourglass_iff hkd] at hpd ⊢
                simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
                  NonVerticalLine.eval_coords] at hpd ⊢
                simp only [lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                  NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hq1 hq2 hp1 hp2
                cases hs1 : σ i₁ <;> cases hs2 : σ i₂ <;>
                  simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at hq1 hq2 hp1 hp2
                · left; exact max_le (by linarith) (by linarith)
                · exfalso; rcases hpd with h | h
                  · linarith [le_max_right (d.line₁.slope * p 0 + d.line₁.intercept)
                      (d.line₂.slope * p 0 + d.line₂.intercept), h]
                  · linarith [min_le_left (d.line₁.slope * p 0 + d.line₁.intercept)
                      (d.line₂.slope * p 0 + d.line₂.intercept), h]
                · exfalso; rcases hpd with h | h
                  · linarith [le_max_left (d.line₁.slope * p 0 + d.line₁.intercept)
                      (d.line₂.slope * p 0 + d.line₂.intercept), h]
                  · linarith [min_le_right (d.line₁.slope * p 0 + d.line₁.intercept)
                      (d.line₂.slope * p 0 + d.line₂.intercept), h]
                · right; exact le_min (by linarith) (by linarith)
              exact (hlInt T hT f hf ⟨q, hqT, hqf⟩).1 p hpT hp_cl hge
            · push Not at h0
              obtain ⟨i₁, hi₁, hv1⟩ := h0
              by_cases h1 : ∀ j < Ls.length, j ≠ i₁ → (getLine Ls j).toLine2D.eval p ≠ 0
              · -- 1 line: 1D open edge cell!
                obtain ⟨f, hf, hhit, ⟨h, hh, hsu⟩, hp_sat⟩ :=
                  edge_slab_face_witness hV hSB_D hT hi₁ hpO hv1 h1
                exact (hlInt T hT f hf hhit).2 h hh i₁ hi₁ hsu p hpT hv1 hp_sat hpH
              · -- ≥ 2 lines: 0D arrangement vertex!
                push Not at h1
                obtain ⟨i₂, hi₂, hne, hv2⟩ := h1
                have hp_v : p ∈ vRes.1.toSet :=
                  (hvCov i₁ hi₁ i₂ hi₂ hne.symm p hv1 hv2).1 ⟨Nat.zero_le _, (hhour_all p).2 hpH⟩
                have hp_vf : p ∈ vFilt.toSet := by
                  rw [hvFilt_set]; exact ⟨hp_v, Set.mem_iUnion₂.2 ⟨T, hT, hpT⟩⟩
                exact hlAcc hp_vf
          · -- Boundary of `T`: covered by `slabBoundaryRegionsM`!
            exact hlBdy T hT p hpT hpO hpH
      · -- Amortized `O((k² + nk) log(n + k²))` complexity arithmetic!
        have hdeg_all := sum_all_deg_le hV
        have hproc_sum : (procIntAll.map fun f ↦ (DCEL.faces[f]!).length).sum ≤
            2 * (Ls.length + 4) ^ 2 :=
          (nodup_range_deg_sum_le hpNd fun f hf ↦ (hpSpec f hf).1).trans hdeg_all
        have hvr_le : vRes.1.length ≤ 2 * (Ls.length + 4) ^ 2 := hvLen.trans hdeg_all
        exact param_query_arith hH_pos hB_pos hBH_sum hDed.len_le hslabs_len hvr_le hvx_sz
          hproc_sum hqSlabs hqDed hqBox hqDCEL hqCnt hqEdge hqVert hqVFilt hqVX hqBot hqLoop

/-- **Theorem 4.3 (`thm:algoParameterized`, `main.tex:458-461`, paper statement for `k ≥ 1`)**:
for any arrangement `D` of `n` double-wedges with `k ≥ 1` hourglasses, `algoParameterizedM`
computes `⋂ d ∈ D, d.toSet` in `O((k² + nk) log(n + k²))` geometric operations. -/
theorem thm_algoParameterized_paper (D : List DoubleWedge) (hk : 1 ≤ countHourglasses D) :
    let out := (algoParameterizedM (D.map DoubleWedge.toData)).eval realGeomOracle
    let n := D.length
    let k := countHourglasses D
    out.toSet = (⋂ d ∈ D, d.toSet) ∧
    (algoParameterizedM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      1800000 * ((k ^ 2 + n * k) * Nat.clog 2 (n + k ^ 2 + 2)) := by
  obtain ⟨hset, hq⟩ := thm_algoParameterized D
  refine ⟨hset, ?_⟩
  set n := D.length
  set k := countHourglasses D
  set L := Nat.clog 2 (n + k ^ 2 + 2)
  have hL1 : 1 ≤ L := by
    have h1 : 1 = Nat.clog 2 2 := by decide
    rw [h1]; exact Nat.clog_mono_right 2 (by omega)
  have hn_nk : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have h1_le : 1 ≤ (k ^ 2 + n * k) * L := by nlinarith
  nlinarith

end Papers.arxiv_2604_23330

end
