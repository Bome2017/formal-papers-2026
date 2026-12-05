module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.CertTypes
public import Papers.arxiv_2606_14625.SupportGeometry

/-!
# Coordinate Assignment and Row-to-Placement Soundness Audit

This module formalizes the symbolic-to-geometric coordinate evaluation map and proves the exact
row-to-placement soundness dictionary connecting the $12$-scaled algebraic equality, escape,
support-cone, and delimiter-guard rows in $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$ to planar
contact geometries and canonical placements of Wetzel's triangle under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14625.evalVarTag`, `Papers.arxiv_2606_14625.coordVec`,
  `Papers.arxiv_2606_14625.buildVarList_nodup`: coordinate assignment and variable-table
  non-duplication.
- `Papers.arxiv_2606_14625.modelChainLength_eq_polyChainLength`: exact agreement between
  encoded SOCP segment norms and `polyChainLength`.
- `Papers.arxiv_2606_14625.buildSupportInequalities_nonneg`,
  `Papers.arxiv_2606_14625.assembleModel_feasible`: feasibility of `assembleModel` from
  canonical wedge-cone and gauge conditions.
- `Papers.arxiv_2606_14625.evalKRow_delimiter_guards`,
  `Papers.arxiv_2606_14625.evalKRow_belowLine11b`,
  `Papers.arxiv_2606_14625.row_to_placement_soundness`,
  `Papers.arxiv_2606_14625.buildBranchModel_case11b_dims`,
  `Papers.arxiv_2606_14625.buildBranchModel_case11c_dims`,
  `Papers.arxiv_2606_14625.case11b_row_to_placement_soundness`,
  `Papers.arxiv_2606_14625.case11c_row_to_placement_soundness`: exact row-to-placement soundness
  audit and unguarded representative `1.1b`/`1.1c` instantiations.

## Source correspondence

- `arXiv:2606.14625`, Appendix A.1 (`app:triangle-normalization`, Table `tab:predicate-dictionary`):
  normalized gauge, branch-local anchors, and exact $12$-scaled algebraic predicate rows.
- `arXiv:2606.14625`, Appendix A.6 (`lem:row-audit`): row-to-placement soundness audit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Real

/-! ### 3. Coordinate Assignment and Row-to-Placement Soundness -/

/-- Evaluates a symbolic `VarTag` under contact points `P : Int → Plane` and anchor scalars. -/
def evalVarTag (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) : VarTag → ℝ
  | .px k2 => (P k2) 0
  | .py k2 => (P k2) 1
  | .xL => xL
  | .xR => xR
  | .yS => yS
  | .yT => yT
  | .xU => xU
  | .xV => xV
  | .xW => xW
  | .yW => yW

@[simp] theorem evalVarTag_px (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) (k2 : Int) :
    evalVarTag P xL xR yS yT xU xV xW yW (.px k2) = (P k2) 0 := by rfl
@[simp] theorem evalVarTag_py (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) (k2 : Int) :
    evalVarTag P xL xR yS yT xU xV xW yW (.py k2) = (P k2) 1 := by rfl
@[simp] theorem evalVarTag_xL (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .xL = xL := by rfl
@[simp] theorem evalVarTag_xR (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .xR = xR := by rfl
@[simp] theorem evalVarTag_yS (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .yS = yS := by rfl
@[simp] theorem evalVarTag_yT (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .yT = yT := by rfl
@[simp] theorem evalVarTag_xU (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .xU = xU := by rfl
@[simp] theorem evalVarTag_xV (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .xV = xV := by rfl
@[simp] theorem evalVarTag_xW (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .xW = xW := by rfl
@[simp] theorem evalVarTag_yW (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalVarTag P xL xR yS yT xU xV xW yW .yW = yW := by rfl

/-- Coordinate vector `ℕ → ℝ` induced by `vars : List VarTag` (`0` out of range). -/
def coordVec (vars : List VarTag) (P : Int → Plane)
    (xL xR yS yT xU xV xW yW : ℝ) (i : Nat) : ℝ :=
  match getListAt? vars i with
  | some v => evalVarTag P xL xR yS yT xU xV xW yW v
  | none => 0

/-- Evaluation formula for `coordVec`. -/
@[simp]
theorem coordVec_apply (vars : List VarTag) (P : Int → Plane)
    (xL xR yS yT xU xV xW yW : ℝ) (i : Nat) :
    coordVec vars P xL xR yS yT xU xV xW yW i =
      match getListAt? vars i with
      | some v => evalVarTag P xL xR yS yT xU xV xW yW v
      | none => 0 := by rfl

private lemma getListAt?_eq_getElem? {α : Type*} (xs : List α) (i : Nat) :
    getListAt? xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih => cases i with | zero => rfl | succ k => exact ih k

/-- Whenever `varIndex vars v = some idx`, `coordVec` evaluates at `idx` to `evalVarTag ... v`. -/
theorem coordVec_of_varIndex {vars : List VarTag} {v : VarTag} {idx : Nat}
    (h : varIndex vars v = some idx) (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    coordVec vars P xL xR yS yT xU xV xW yW idx = evalVarTag P xL xR yS yT xU xV xW yW v := by
  obtain ⟨hlt, hbeq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  have hget : getListAt? vars idx = some v := by
    rw [getListAt?_eq_getElem?, List.getElem?_eq_getElem hlt, beq_iff_eq.mp hbeq]
  rw [coordVec_apply, hget]

/-- Every variable `v ∈ vars` has a lookup index `varIndex vars v = some idx` recovering its
symbolic value under `coordVec`. -/
theorem exists_varIndex_of_mem {vars : List VarTag} {v : VarTag} (hv : v ∈ vars)
    (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    ∃ idx : Nat, varIndex vars v = some idx ∧
      coordVec vars P xL xR yS yT xU xV xW yW idx =
        evalVarTag P xL xR yS yT xU xV xW yW v := by
  have hsome : ∃ idx, varIndex vars v = some idx := by
    induction vars with
    | nil => cases hv
    | cons a rest ih =>
        change ∃ idx, (a :: rest).findIdx? (· == v) = some idx
        rw [List.findIdx?_cons]
        cases ha : (a == v) with
        | true => exact ⟨0, rfl⟩
        | false =>
            have hmem : v ∈ rest := (List.mem_cons.mp hv).resolve_left
              (fun heq ↦ by rw [heq, beq_self_eq_true] at ha; cases ha)
            obtain ⟨idx, hidx⟩ := ih hmem
            exact ⟨idx + 1, congrArg (Option.map (· + 1)) hidx⟩
  obtain ⟨idx, hidx⟩ := hsome
  exact ⟨idx, hidx, coordVec_of_varIndex hidx P xL xR yS yT xU xV xW yW⟩

/-- On a duplicate-free variable list `vars`, `varIndex vars v = some idx` holds if and only if
`getListAt? vars idx = some v`. -/
theorem varIndex_eq_some_iff_of_nodup {vars : List VarTag} (hnd : vars.Nodup)
    (v : VarTag) (idx : Nat) :
    varIndex vars v = some idx ↔ getListAt? vars idx = some v := by
  rw [getListAt?_eq_getElem?]
  change vars.findIdx? (· == v) = some idx ↔ vars[idx]? = some v
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨fun ⟨hlt, hbeq, _⟩ ↦ by rw [List.getElem?_eq_getElem hlt, beq_iff_eq.mp hbeq],
    fun hget ↦ ?_⟩
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨hlt, beq_iff_eq.mpr hv, fun j hji hbeq ↦ ?_⟩
  have heq : vars[j]'(Nat.lt_trans hji hlt) = vars[idx] := (beq_iff_eq.mp hbeq).trans hv.symm
  exact absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hji)

private def addVarIf (acc : List VarTag) (vo : Option VarTag) : List VarTag :=
  match vo with
  | some v => if acc.contains v then acc else acc ++ [v]
  | none => acc

private def foldVarStep (acc : List VarTag) (k2 : Int) : List VarTag :=
  addVarIf (addVarIf acc (pxOpt k2)) (pyOpt k2)

private lemma nodup_addVarIf {acc : List VarTag} (hnd : acc.Nodup) (vo : Option VarTag) :
    (addVarIf acc vo).Nodup := by
  cases vo with
  | none => exact hnd
  | some v =>
      dsimp [addVarIf]; split_ifs with hc
      · exact hnd
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun x hx y hy hxy ↦ by
          rw [List.mem_singleton.mp hy] at hxy; subst hxy
          exact absurd (List.contains_iff_mem.mpr hx) hc⟩

private lemma mem_addVarIf_mono {acc : List VarTag} {u : VarTag} (hu : u ∈ acc)
    (vo : Option VarTag) : u ∈ addVarIf acc vo := by
  cases vo with
  | none => exact hu
  | some v =>
      dsimp [addVarIf]; split_ifs
      · exact hu
      · exact List.mem_append_left _ hu

private lemma mem_addVarIf_self (acc : List VarTag) (v : VarTag) :
    v ∈ addVarIf acc (some v) := by
  dsimp [addVarIf]; split_ifs with hc
  · exact List.contains_iff_mem.mp hc
  · exact List.mem_append_right _ (List.mem_singleton_self v)

private lemma nodup_addOpt (b : Bool) (v : VarTag) (acc : List VarTag) (hnd : acc.Nodup) :
    (if b && !acc.contains v then acc ++ [v] else acc).Nodup := by
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton v, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton.mp hy] at hxy; subst hxy
      exact Bool.eq_false_iff.mp hc.2 (List.contains_iff_mem.mpr hx)⟩
  · exact hnd

private lemma mem_addOpt_of_mem {b : Bool} {v u : VarTag} {acc : List VarTag} (hu : u ∈ acc) :
    u ∈ (if b && !acc.contains v then acc ++ [v] else acc) := by
  split_ifs
  · exact List.mem_append_left _ hu
  · exact hu

private lemma mem_addOpt_self {b : Bool} (hb : b = true) (v : VarTag) (acc : List VarTag) :
    v ∈ (if b && !acc.contains v then acc ++ [v] else acc) := by
  subst hb; split_ifs with hc
  · exact List.mem_append_right _ (List.mem_singleton_self v)
  · by_cases hm : v ∈ acc
    · exact hm
    · exact absurd (by simp [hm]) hc

/-- The canonical variable table `buildVarList` has no duplicate tags. -/
theorem buildVarList_nodup (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    (buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW).Nodup := by
  have hfold : ∀ (xs : List Int) (acc : List VarTag), acc.Nodup →
      (xs.foldl foldVarStep acc).Nodup := by
    intro xs; induction xs with
    | nil => intro acc hnd; exact hnd
    | cons k2 rest ih =>
        intro acc hnd; exact ih _ (nodup_addVarIf (nodup_addVarIf hnd _) _)
  exact nodup_addOpt hasW .yW _ (nodup_addOpt hasW .xW _ (nodup_addOpt hasV .xV _
    (nodup_addOpt hasU .xU _ (nodup_addOpt hasT .yT _ (nodup_addOpt hasS .yS _
    (nodup_addOpt hasR .xR _ (nodup_addOpt hasL .xL _ (nodup_addOpt hasXmax6 (.px 12) _
    (nodup_addOpt hasXmin6 (.px (-12)) _ (nodup_addOpt hasY0 (.py 0) _
    (hfold pts2 [] List.nodup_nil)))))))))))

private lemma mem_foldVarStep_mono (xs : List Int) {acc : List VarTag} {v : VarTag}
    (hv : v ∈ acc) : v ∈ xs.foldl foldVarStep acc := by
  induction xs generalizing acc with
  | nil => exact hv
  | cons k2 rest ih => exact ih (mem_addVarIf_mono (mem_addVarIf_mono hv _) _)

private lemma pxOpt_of_ne {k2 : Int} (hne : k2 ≠ -6) : pxOpt k2 = some (VarTag.px k2) := by
  change (if k2 == -6 then none else some (VarTag.px k2)) = some (VarTag.px k2)
  simp [beq_eq_false_iff_ne.mpr hne]

private lemma pyOpt_of_ne {k2 : Int} (h1 : k2 ≠ -6) (h2 : k2 ≠ 6) :
    pyOpt k2 = some (VarTag.py k2) := by
  change (if (k2 == -6 || k2 == 6) then none else some (VarTag.py k2)) = some (VarTag.py k2)
  simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

/-- Every active horizontal contact variable `.px k2` (`k2 ∈ pts2`, `k2 ≠ -6`) belongs to
`buildVarList`. -/
theorem px_mem_buildVarList {pts2 : List Int} {k2 : Int} (hk : k2 ∈ pts2) (hne : k2 ≠ -6)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    .px k2 ∈ buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW := by
  suffices hbase : ∀ acc : List VarTag, VarTag.px k2 ∈ pts2.foldl foldVarStep acc from
    mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (hbase [])))))))))))
  induction pts2 with
  | nil => cases hk
  | cons j rest ih =>
      intro acc; rcases List.mem_cons.mp hk with rfl | hrest
      · refine mem_foldVarStep_mono rest ?_
        dsimp [foldVarStep]; rw [pxOpt_of_ne hne]
        exact mem_addVarIf_mono (mem_addVarIf_self acc _) _
      · exact ih hrest _

/-- Every active vertical contact variable `.py k2` (`k2 ∈ pts2`, `k2 ≠ -6`, `k2 ≠ 6`) belongs to
`buildVarList`. -/
theorem py_mem_buildVarList {pts2 : List Int} {k2 : Int} (hk : k2 ∈ pts2)
    (hne1 : k2 ≠ -6) (hne2 : k2 ≠ 6)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    .py k2 ∈ buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW := by
  suffices hbase : ∀ acc : List VarTag, VarTag.py k2 ∈ pts2.foldl foldVarStep acc from
    mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (hbase [])))))))))))
  induction pts2 with
  | nil => cases hk
  | cons j rest ih =>
      intro acc; rcases List.mem_cons.mp hk with rfl | hrest
      · refine mem_foldVarStep_mono rest ?_
        dsimp [foldVarStep]; rw [pyOpt_of_ne hne1 hne2]; exact mem_addVarIf_self _ _
      · exact ih hrest _

/-- Membership of optional gauge and anchor variables in `buildVarList`. -/
theorem flag_mem_buildVarList (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    let vars := buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
    (hasY0 = true → .py 0 ∈ vars) ∧ (hasXmin6 = true → .px (-12) ∈ vars) ∧
    (hasXmax6 = true → .px 12 ∈ vars) ∧ (hasL = true → .xL ∈ vars) ∧
    (hasR = true → .xR ∈ vars) ∧ (hasS = true → .yS ∈ vars) ∧
    (hasT = true → .yT ∈ vars) ∧ (hasU = true → .xU ∈ vars) ∧
    (hasV = true → .xV ∈ vars) ∧ (hasW = true → .xW ∈ vars ∧ .yW ∈ vars) :=
  ⟨fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_self h _ _)))))))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_self h _ _))))))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_self h _ _)))))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_self h _ _))))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_self h _ _)))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_of_mem (mem_addOpt_self h _ _))))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem
      (mem_addOpt_self h _ _)))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_self h _ _))),
   fun h ↦ mem_addOpt_of_mem (mem_addOpt_of_mem (mem_addOpt_self h _ _)),
   fun h ↦ ⟨mem_addOpt_of_mem (mem_addOpt_self h _ _), mem_addOpt_self h _ _⟩⟩

/-! #### Exact Algebraic Identities for `12`-Scaled `KInt` Constants -/

@[simp] theorem toReal_kOne12 : kOne12.toReal = 12 := by
  change ((12 : Int) : ℝ) + (0 : Int) * √2 + (0 : Int) * √3 + (0 : Int) * √6 = 12; norm_num
@[simp] theorem toReal_kNegOne12 : kNegOne12.toReal = -12 := by
  change ((-12 : Int) : ℝ) + (0 : Int) * √2 + (0 : Int) * √3 + (0 : Int) * √6 = -12; norm_num
@[simp] theorem toReal_kB12 : kB12.toReal = 12 * sideB := by
  change ((8 : Int) : ℝ) + (0 : Int) * √2 + (2 : Int) * √3 + (0 : Int) * √6 = 12 * ((4 + √3) / 6)
  push_cast; ring
@[simp] theorem toReal_kNegB12 : kNegB12.toReal = -12 * sideB := by
  change ((-8 : Int) : ℝ) + (0 : Int) * √2 + (-2 : Int) * √3 + (0 : Int) * √6 =
    -12 * ((4 + √3) / 6); push_cast; ring
@[simp] theorem toReal_kTan30_12 : kTan30_12.toReal = 4 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (4 : Int) * √3 + (0 : Int) * √6 = 4 * √3
  push_cast; ring
@[simp] theorem toReal_kNegTan30_12 : kNegTan30_12.toReal = -4 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (-4 : Int) * √3 + (0 : Int) * √6 = -4 * √3
  push_cast; ring
@[simp] theorem toReal_kTan60_12 : kTan60_12.toReal = 12 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (12 : Int) * √3 + (0 : Int) * √6 = 12 * √3
  push_cast; ring
@[simp] theorem toReal_kNegTan60_12 : kNegTan60_12.toReal = -12 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (-12 : Int) * √3 + (0 : Int) * √6 = -12 * √3
  push_cast; ring
@[simp] theorem toReal_kTan75_12 : kTan75_12.toReal = 24 + 12 * Real.sqrt 3 := by
  change ((24 : Int) : ℝ) + (0 : Int) * √2 + (12 : Int) * √3 + (0 : Int) * √6 = 24 + 12 * √3
  push_cast; ring
@[simp] theorem toReal_kNegTan75_12 : kNegTan75_12.toReal = -(24 + 12 * Real.sqrt 3) := by
  change ((-24 : Int) : ℝ) + (0 : Int) * √2 + (-12 : Int) * √3 + (0 : Int) * √6 = -(24 + 12 * √3)
  push_cast; ring
@[simp] theorem toReal_kCos30_12 : kCos30_12.toReal = 6 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (6 : Int) * √3 + (0 : Int) * √6 = 6 * √3
  push_cast; ring
@[simp] theorem toReal_kNegCos30_12 : kNegCos30_12.toReal = -6 * Real.sqrt 3 := by
  change ((0 : Int) : ℝ) + (0 : Int) * √2 + (-6 : Int) * √3 + (0 : Int) * √6 = -6 * √3
  push_cast; ring
@[simp] theorem toReal_kSin30_12 : kSin30_12.toReal = 6 := by
  change ((6 : Int) : ℝ) + (0 : Int) * √2 + (0 : Int) * √3 + (0 : Int) * √6 = 6; norm_num
@[simp] theorem toReal_kNegSin30_12 : kNegSin30_12.toReal = -6 := by
  change ((-6 : Int) : ℝ) + (0 : Int) * √2 + (0 : Int) * √3 + (0 : Int) * √6 = -6; norm_num
@[simp] theorem toReal_kCos75_12 : kCos75_12.toReal = 12 * Real.cos (deg 75) := by
  rw [cos_deg_75]
  change ((0 : Int) : ℝ) + (-3 : Int) * √2 + (0 : Int) * √3 + (3 : Int) * √6 =
    12 * ((√6 - √2) / 4); push_cast; ring
@[simp] theorem toReal_kNegCos75_12 : kNegCos75_12.toReal = -12 * Real.cos (deg 75) := by
  rw [cos_deg_75]
  change ((0 : Int) : ℝ) + (3 : Int) * √2 + (0 : Int) * √3 + (-3 : Int) * √6 =
    -12 * ((√6 - √2) / 4); push_cast; ring
@[simp] theorem toReal_kSin75_12 : kSin75_12.toReal = 12 * Real.sin (deg 75) := by
  rw [sin_deg_75]
  change ((0 : Int) : ℝ) + (3 : Int) * √2 + (0 : Int) * √3 + (3 : Int) * √6 =
    12 * ((√6 + √2) / 4); push_cast; ring
@[simp] theorem toReal_kNegSin75_12 : kNegSin75_12.toReal = -12 * Real.sin (deg 75) := by
  rw [sin_deg_75]
  change ((0 : Int) : ℝ) + (-3 : Int) * √2 + (0 : Int) * √3 + (-3 : Int) * √6 =
    -12 * ((√6 + √2) / 4); push_cast; ring

/-- Exact tangent relation `sin 75° = (2 + sqrt 3) * cos 75°` with `0 < cos 75°`. -/
theorem sin_deg_75_eq_mul_cos :
    Real.sin (deg 75) = (2 + Real.sqrt 3) * Real.cos (deg 75) ∧ 0 < Real.cos (deg 75) := by
  rw [sin_deg_75, cos_deg_75]
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← h23]
    calc Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = Real.sqrt 3 ^ 2 * Real.sqrt 2 := by ring
      _ = 3 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hlt26 : Real.sqrt 2 < Real.sqrt 6 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith⟩
  calc (Real.sqrt 6 + Real.sqrt 2) / 4
      = (2 * Real.sqrt 6 - 2 * Real.sqrt 2 + Real.sqrt 3 * Real.sqrt 6 -
          Real.sqrt 3 * Real.sqrt 2) / 4 := by rw [h36, mul_comm (Real.sqrt 3), h23]; ring
    _ = (2 + Real.sqrt 3) * ((Real.sqrt 6 - Real.sqrt 2) / 4) := by ring

/-! #### Polygonal Chain Length and Row-to-Placement Soundness -/

private lemma evalKRow_encodeRow_nil (z : Nat → ℝ) (vars : List VarTag) :
    evalKRow z (encodeRow vars []) = 0 := rfl

private lemma evalKRow_encodeRow_append (z : Nat → ℝ) (vars : List VarTag)
    (t1 t2 : List (VarTag × KInt)) :
    evalKRow z (encodeRow vars (t1 ++ t2)) =
      evalKRow z (encodeRow vars t1) + evalKRow z (encodeRow vars t2) := by
  change (List.map _ (List.filterMap _ (t1 ++ t2))).sum = _
  rw [List.filterMap_append, List.map_append, List.sum_append]; rfl

private lemma evalKRow_encodeRow_cons {vars : List VarTag} {v : VarTag} (hv : v ∈ vars)
    (c : KInt) (rest : List (VarTag × KInt))
    (P : Int → Plane) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeRow vars ((v, c) :: rest)) =
      c.toReal * evalVarTag P xL xR yS yT xU xV xW yW v +
        evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeRow vars rest) := by
  obtain ⟨idx, hidx, hval⟩ := exists_varIndex_of_mem hv P xL xR yS yT xU xV xW yW
  have hcons : encodeRow vars ((v, c) :: rest) = (idx, c) :: encodeRow vars rest := by
    change List.filterMap _ ((v, c) :: rest) = _; simp [hidx]; rfl
  have heval : ∀ (z : Nat → ℝ) (i : Nat) (k : KInt) (rs : List (Nat × KInt)),
      evalKRow z ((i, k) :: rs) = k.toReal * z i + evalKRow z rs := fun _ _ _ _ ↦ rfl
  rw [hcons, heval, hval]

private lemma px_eq_zero_of_pxOpt_none {P : Int → Plane}
    (hPn0 : (P (-6)) 0 = 0) {k2 : Int} (h : pxOpt k2 = none) : (P k2) 0 = 0 := by
  have h6 : k2 = -6 := by
    by_contra hne; rw [pxOpt_of_ne hne] at h; cases h
  subst h6; exact hPn0

private lemma py_eq_zero_of_pyOpt_none {P : Int → Plane}
    (hPn1 : (P (-6)) 1 = 0) (hP6 : (P 6) 1 = 0) {k2 : Int} (h : pyOpt k2 = none) :
    (P k2) 1 = 0 := by
  by_cases h1 : k2 = -6
  · subst h1; exact hPn1
  · by_cases h2 : k2 = 6
    · subst h2; exact hP6
    · rw [pyOpt_of_ne h1 h2] at h; cases h

private lemma evalKRow_encodeRow_px_some {vars : List VarTag} {P : Int → Plane}
    {k2 : Int} (hx : k2 ≠ -6 → .px k2 ∈ vars) {vx : VarTag} (h : pxOpt k2 = some vx)
    {c : KInt} {xL xR yS yT xU xV xW yW : ℝ} :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeRow vars [(vx, c)]) =
      c.toReal * (P k2) 0 := by
  have h6 : k2 ≠ -6 := by rintro rfl; cases h
  rw [pxOpt_of_ne h6] at h; cases h
  rw [evalKRow_encodeRow_cons (hx h6), evalKRow_encodeRow_nil, evalVarTag_px, add_zero]

private lemma evalKRow_encodeRow_py_some {vars : List VarTag} {P : Int → Plane}
    {k2 : Int} (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) {vy : VarTag} (h : pyOpt k2 = some vy)
    {c : KInt} {xL xR yS yT xU xV xW yW : ℝ} :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeRow vars [(vy, c)]) =
      c.toReal * (P k2) 1 := by
  by_cases h1 : k2 = -6
  · subst h1; cases h
  · by_cases h2 : k2 = 6
    · subst h2; cases h
    · rw [pyOpt_of_ne h1 h2] at h; cases h
      rw [evalKRow_encodeRow_cons (hy h1 h2), evalKRow_encodeRow_nil, evalVarTag_py, add_zero]

/-- Under the normalized base gauge `P (-6) = (0, 0)` and `(P 6) 1 = 0`, `modelChainLength` on
`buildSegRows vars pts2` equals `polyChainLength (pts2.map P)`. -/
theorem modelChainLength_eq_polyChainLength {vars : List VarTag} {pts2 : List Int}
    {P : Int → Plane} (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (hx : ∀ k2 ∈ pts2, k2 ≠ -6 → .px k2 ∈ vars)
    (hy : ∀ k2 ∈ pts2, k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (numVars : Nat) (eqs : List (List (Nat × KInt)))
    (ineqs : List (List (Nat × KInt) × KInt))
    (xL xR yS yT xU xV xW yW : ℝ) :
    modelChainLength ⟨numVars, buildSegRows vars pts2, eqs, ineqs⟩
      (coordVec vars P xL xR yS yT xU xV xW yW) = polyChainLength (pts2.map P) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  have hdiff : ∀ (v1 v2 : Option VarTag) (r1 r2 : ℝ),
      (v1 = none → r1 = 0) →
      (∀ v, v1 = some v → v ∈ vars ∧ evalVarTag P xL xR yS yT xU xV xW yW v = r1) →
      (v2 = none → r2 = 0) →
      (∀ v, v2 = some v → v ∈ vars ∧ evalVarTag P xL xR yS yT xU xV xW yW v = r2) →
      evalIntRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeDiff vars v1 v2) =
        r2 - r1 := by
    intro v1 v2 r1 r2 h1n h1s h2n h2s
    have happ : ∀ (z : Nat → ℝ) (a b : List (Nat × Int)),
        evalIntRow z (a ++ b) = evalIntRow z a + evalIntRow z b := fun z a b ↦ by
      change (List.map _ (a ++ b)).sum = _; rw [List.map_append, List.sum_append]; rfl
    change evalIntRow _ (_ ++ _) = r2 - r1
    rw [happ]
    cases v1 with
    | none =>
        cases v2 with
        | none => dsimp only; rw [h1n rfl, h2n rfl]; change (0 : ℝ) + 0 = 0 - 0; ring
        | some u2 =>
            dsimp only
            obtain ⟨hu2, hr2⟩ := h2s u2 rfl
            obtain ⟨i2, hi2, hv2⟩ := exists_varIndex_of_mem hu2 P xL xR yS yT xU xV xW yW
            rw [h1n rfl, hi2]
            change ((1 : Int) : ℝ) * coordVec vars P xL xR yS yT xU xV xW yW i2 + 0 + 0 = r2 - 0
            rw [hv2, hr2]; push_cast; ring
    | some u1 =>
        obtain ⟨hu1, hr1⟩ := h1s u1 rfl
        obtain ⟨i1, hi1, hv1⟩ := exists_varIndex_of_mem hu1 P xL xR yS yT xU xV xW yW
        cases v2 with
        | none =>
            dsimp only
            rw [h2n rfl, hi1]
            change 0 + (((-1 : Int) : ℝ) * coordVec vars P xL xR yS yT xU xV xW yW i1 + 0) =
              0 - r1
            rw [hv1, hr1]; push_cast; ring
        | some u2 =>
            dsimp only
            obtain ⟨hu2, hr2⟩ := h2s u2 rfl
            obtain ⟨i2, hi2, hv2⟩ := exists_varIndex_of_mem hu2 P xL xR yS yT xU xV xW yW
            rw [hi1, hi2]
            change ((1 : Int) : ℝ) * coordVec vars P xL xR yS yT xU xV xW yW i2 + 0 +
              (((-1 : Int) : ℝ) * coordVec vars P xL xR yS yT xU xV xW yW i1 + 0) = r2 - r1
            rw [hv1, hv2, hr1, hr2]; push_cast; ring
  have hpx_n : ∀ k2, pxOpt k2 = none → (P k2) 0 = 0 := fun k2 h ↦ by
    by_cases h6 : k2 = -6; · subst h6; exact hPn0
    · rw [pxOpt_of_ne h6] at h; cases h
  have hpx_s : ∀ k2 (hk : k2 ≠ -6 → .px k2 ∈ vars) v, pxOpt k2 = some v →
      v ∈ vars ∧ evalVarTag P xL xR yS yT xU xV xW yW v = (P k2) 0 := fun k2 hk v h ↦ by
    by_cases h6 : k2 = -6; · subst h6; cases h
    · rw [pxOpt_of_ne h6] at h; cases h; exact ⟨hk h6, rfl⟩
  have hpy_n : ∀ k2, pyOpt k2 = none → (P k2) 1 = 0 := fun k2 h ↦ by
    by_cases h1 : k2 = -6; · subst h1; exact hPn1
    · by_cases h2 : k2 = 6; · subst h2; exact hP6
      · rw [pyOpt_of_ne h1 h2] at h; cases h
  have hpy_s : ∀ k2 (hk : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) v, pyOpt k2 = some v →
      v ∈ vars ∧ evalVarTag P xL xR yS yT xU xV xW yW v = (P k2) 1 := fun k2 hk v h ↦ by
    by_cases h1 : k2 = -6; · subst h1; cases h
    · by_cases h2 : k2 = 6; · subst h2; cases h
      · rw [pyOpt_of_ne h1 h2] at h; cases h; exact ⟨hk h1 h2, rfl⟩
  induction pts2 with
  | nil => rfl
  | cons k1 rest ih =>
      cases rest with
      | nil => rfl
      | cons k2 tail =>
          have hx1 := hx k1 List.mem_cons_self
          have hx2 := hx k2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hy1 := hy k1 List.mem_cons_self
          have hy2 := hy k2 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hdx := hdiff (pxOpt k1) (pxOpt k2) ((P k1) 0) ((P k2) 0)
            (hpx_n k1) (hpx_s k1 hx1) (hpx_n k2) (hpx_s k2 hx2)
          have hdy := hdiff (pyOpt k1) (pyOpt k2) ((P k1) 1) ((P k2) 1)
            (hpy_n k1) (hpy_s k1 hy1) (hpy_n k2) (hpy_s k2 hy2)
          have htail := ih (fun k hk ↦ hx k (List.mem_cons_of_mem _ hk))
            (fun k hk ↦ hy k (List.mem_cons_of_mem _ hk))
          have hseg : Real.sqrt (((P k2) 0 - (P k1) 0) ^ 2 + ((P k2) 1 - (P k1) 1) ^ 2) =
              dist (P k1) (P k2) := by
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
            simp only [Real.dist_eq, sq_abs]; congr 1; ring
          change Real.sqrt (evalIntRow _ _ ^ 2 + evalIntRow _ _ ^ 2) +
            modelChainLength ⟨numVars, buildSegRows vars (k2 :: tail), eqs, ineqs⟩ _ =
            dist (P k1) (P k2) + polyChainLength ((k2 :: tail).map P)
          rw [hdx, hdy, hseg, htail]

/-- Side-incidence evaluation for `rowOnlineL` (`30°` side of `T_L`). -/
theorem evalKRow_rowOnlineL {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) (hL : .xL ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineL vars k2) =
      12 * ((Real.sqrt 3 / 3) * ((P k2) 0 - xL) - (P k2) 1) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hL, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineR` (`150°` side of `T_R`). -/
theorem evalKRow_rowOnlineR {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) (hR : .xR ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineR vars k2) =
      12 * ((Real.sqrt 3 / 3) * (xR - (P k2) 0) - (P k2) 1) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hR, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineS` (`120°` side of `T_S`). -/
theorem evalKRow_rowOnlineS {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxm : .px (-12) ∈ vars) (hS : .yS ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineS vars k2) =
      12 * (yS - (P k2) 1 - Real.sqrt 3 * ((P k2) 0 - (P (-12)) 0)) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxm, evalKRow_encodeRow_cons hS, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineT` (`60°` side of `T_T`). -/
theorem evalKRow_rowOnlineT {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxp : .px 12 ∈ vars) (hT : .yT ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineT vars k2) =
      12 * (yT - (P k2) 1 - Real.sqrt 3 * ((P 12) 0 - (P k2) 0)) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxp, evalKRow_encodeRow_cons hT, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineWl` (left steep side of `T_W`). -/
theorem evalKRow_rowOnlineWl {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxW : .xW ∈ vars) (hyW : .yW ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineWl vars k2) =
      12 * (yW - (P k2) 1 + (2 + Real.sqrt 3) * ((P k2) 0 - xW)) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxW, evalKRow_encodeRow_cons hyW, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineWr` (right steep side of `T_W`). -/
theorem evalKRow_rowOnlineWr {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxW : .xW ∈ vars) (hyW : .yW ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineWr vars k2) =
      12 * (yW - (P k2) 1 - (2 + Real.sqrt 3) * ((P k2) 0 - xW)) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxW, evalKRow_encodeRow_cons hyW, evalKRow_encodeRow_nil]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Side-incidence evaluation for `rowOnlineU` (`-30°` side of `T_U` at `P_{-4}`). -/
theorem evalKRow_rowOnlineU {vars : List VarTag} {P : Int → Plane}
    (hx : .px (-8) ∈ vars) (hy : .py (-8) ∈ vars) (hy0 : .py 0 ∈ vars) (hU : .xU ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineU vars) =
      12 * ((P 0) 1 - (P (-8)) 1 - (Real.sqrt 3 / 3) * ((P (-8)) 0 - xU)) := by
  change evalKRow _ (encodeRow vars (_ :: _ :: _ :: _ :: [])) = _
  rw [evalKRow_encodeRow_cons hx, evalKRow_encodeRow_cons hy, evalKRow_encodeRow_cons hy0,
    evalKRow_encodeRow_cons hU, evalKRow_encodeRow_nil]
  simp; ring

/-- Side-incidence evaluation for `rowOnlineV` (`30°` side of `T_V` at `P_4`). -/
theorem evalKRow_rowOnlineV {vars : List VarTag} {P : Int → Plane}
    (hx : .px 8 ∈ vars) (hy : .py 8 ∈ vars) (hy0 : .py 0 ∈ vars) (hV : .xV ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowOnlineV vars) =
      12 * ((P 0) 1 - (P 8) 1 + (Real.sqrt 3 / 3) * ((P 8) 0 - xV)) := by
  change evalKRow _ (encodeRow vars (_ :: _ :: _ :: _ :: [])) = _
  rw [evalKRow_encodeRow_cons hx, evalKRow_encodeRow_cons hy, evalKRow_encodeRow_cons hy0,
    evalKRow_encodeRow_cons hV, evalKRow_encodeRow_nil]
  simp; ring

/-- Escape evaluation for `rowFarL` (`d(L P_k, 30°) - b` scaled by `12`). -/
theorem evalKRow_rowFarL {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) (hL : .xL ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarL vars k2).1 +
      (rowFarL vars k2).2.toReal =
      12 * (dirDist (P k2 - !₂[xL, 0]) (shortNormalAngle .T_L) - sideB) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) + kNegB12.toReal = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hL, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Escape evaluation for `rowFarR` (`d(R P_k, 150°) - b` scaled by `12`). -/
theorem evalKRow_rowFarR {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars) (hR : .xR ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarR vars k2).1 +
      (rowFarR vars k2).2.toReal =
      12 * (dirDist (P k2 - !₂[xR, 0]) (shortNormalAngle .T_R) - sideB) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) + kNegB12.toReal = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hR, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Escape evaluation for `rowFarU` (`d(U P_5, -30°) - b` scaled by `12`). -/
theorem evalKRow_rowFarU {vars : List VarTag} {P : Int → Plane}
    (hx : .px 10 ∈ vars) (hy : .py 10 ∈ vars) (hy0 : .py 0 ∈ vars) (hU : .xU ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarU vars).1 +
      (rowFarU vars).2.toReal =
      12 * (dirDist (P 10 - !₂[xU, (P 0) 1]) (shortNormalAngle .T_U) - sideB) := by
  have hrow : (rowFarU vars).1 = encodeRow vars
      [(.px 10, kCos30_12), (.xU, kNegCos30_12), (.py 10, kNegSin30_12), (.py 0, kSin30_12)] ∧
      (rowFarU vars).2 = kNegB12 := ⟨rfl, rfl⟩
  rw [hrow.1, hrow.2, evalKRow_encodeRow_cons hx, evalKRow_encodeRow_cons hU,
    evalKRow_encodeRow_cons hy, evalKRow_encodeRow_cons hy0, evalKRow_encodeRow_nil,
    dirDist_shortNormal_eq]
  simp; ring

/-- Escape evaluation for `rowFarV` (`d(V P_{-5}, -150°) - b` scaled by `12`). -/
theorem evalKRow_rowFarV {vars : List VarTag} {P : Int → Plane}
    (hx : .px (-10) ∈ vars) (hy : .py (-10) ∈ vars) (hy0 : .py 0 ∈ vars) (hV : .xV ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarV vars).1 +
      (rowFarV vars).2.toReal =
      12 * (dirDist (P (-10) - !₂[xV, (P 0) 1]) (shortNormalAngle .T_V) - sideB) := by
  have hrow : (rowFarV vars).1 = encodeRow vars
      [(.px (-10), kNegCos30_12), (.xV, kCos30_12), (.py (-10), kNegSin30_12),
       (.py 0, kSin30_12)] ∧ (rowFarV vars).2 = kNegB12 := ⟨rfl, rfl⟩
  rw [hrow.1, hrow.2, evalKRow_encodeRow_cons hx, evalKRow_encodeRow_cons hV,
    evalKRow_encodeRow_cons hy, evalKRow_encodeRow_cons hy0, evalKRow_encodeRow_nil,
    dirDist_shortNormal_eq]
  simp; ring

/-- Escape evaluation for `rowFarWr` (`d(W P_k, -75°) - b` scaled by `12`). -/
theorem evalKRow_rowFarWr {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxW : .xW ∈ vars) (hyW : .yW ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarWr vars k2).1 +
      (rowFarWr vars k2).2.toReal =
      12 * (dirDist (P k2 - !₂[xW, yW]) (shortNormalAngle .T_W) - sideB) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars (((_ ++ _) ++ _) ++ _)) + kNegB12.toReal = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxW, evalKRow_encodeRow_nil,
    evalKRow_encodeRow_cons hyW, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Escape evaluation for `rowFarWl` (`d(W P_k, -105°) - b` scaled by `12`). -/
theorem evalKRow_rowFarWl {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0) {k2 : Int}
    (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hxW : .xW ∈ vars) (hyW : .yW ∈ vars) (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (rowFarWl vars k2).1 +
      (rowFarWl vars k2).2.toReal =
      12 * (dirDist (P k2 - !₂[xW, yW]) (shortNormalAngle .T_W') - sideB) := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  change evalKRow _ (encodeRow vars (((_ ++ _) ++ _) ++ _)) + kNegB12.toReal = _
  rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append, evalKRow_encodeRow_append,
    evalKRow_encodeRow_cons hxW, evalKRow_encodeRow_nil,
    evalKRow_encodeRow_cons hyW, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
  cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
  · rw [evalKRow_encodeRow_nil, px_eq_zero_of_pxOpt_none hPn0 hpx,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some hy hpy,
      px_eq_zero_of_pxOpt_none hPn0 hpx]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_nil,
      py_eq_zero_of_pyOpt_none hPn1 hP6 hpy]; simp; ring
  · rw [evalKRow_encodeRow_px_some hx hpx, evalKRow_encodeRow_py_some hy hpy]; simp; ring

/-- Exact evaluation of the five delimiter guard rows (`T_{L'}`, `T_{R'}`, `T_T`, `T_S`, `T_{V'}`)
as `12`-scaled directional escape margins `12 * (dirDist (X - A) (shortNormalAngle o) - sideB)`. -/
theorem evalKRow_delimiter_guards {vars : List VarTag} {P : Int → Plane} (hP6 : (P 6) 1 = 0)
    (xL xR yS yT xU xV xW yW : ℝ) :
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    (.px 12 ∈ vars → .xL ∈ vars →
      evalKRow z (encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)]) + kNegB12.toReal =
        12 * (dirDist (P 12 - !₂[xL, 0]) (shortNormalAngle .T_L') - sideB)) ∧
    (.xR ∈ vars → .px (-12) ∈ vars →
      evalKRow z (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal =
        12 * (dirDist (P (-12) - !₂[xR, 0]) (shortNormalAngle .T_R') - sideB)) ∧
    (.yT ∈ vars →
      evalKRow z (encodeRow vars [(.yT, kOne12)]) + kNegB12.toReal =
        12 * (dirDist (P 6 - !₂[(P 12) 0, yT]) (shortNormalAngle .T_T) - sideB)) ∧
    (.yS ∈ vars →
      evalKRow z (encodeRow vars [(.yS, kOne12)]) + kNegB12.toReal =
        12 * (dirDist (P 6 - !₂[(P (-12)) 0, yS]) (shortNormalAngle .T_S) - sideB)) ∧
    (.xV ∈ vars → .px (-12) ∈ vars →
      evalKRow z (encodeRow vars [(.xV, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal =
        12 * (dirDist (P (-12) - !₂[xV, (P 0) 1]) (shortNormalAngle .T_V') - sideB)) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [evalKRow_encodeRow_cons h1, evalKRow_encodeRow_cons h2, evalKRow_encodeRow_nil,
      dirDist_shortNormal_eq]; simp; ring
  · rw [evalKRow_encodeRow_cons h1, evalKRow_encodeRow_cons h2, evalKRow_encodeRow_nil,
      dirDist_shortNormal_eq]; simp; ring
  · rw [evalKRow_encodeRow_cons h1, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
    simp [hP6]; ring
  · rw [evalKRow_encodeRow_cons h1, evalKRow_encodeRow_nil, dirDist_shortNormal_eq]
    simp [hP6]; ring
  · rw [evalKRow_encodeRow_cons h1, evalKRow_encodeRow_cons h2, evalKRow_encodeRow_nil,
      dirDist_shortNormal_eq]; simp; ring

/-- Closed side-containment evaluation for the `below_line` row in representative model `1.1b`
(`P_{-2}` weakly below the `75°` line through `W`, scaled by `12`). -/
theorem evalKRow_belowLine11b {vars : List VarTag} {P : Int → Plane}
    (hx : .px (-4) ∈ vars) (hy : .py (-4) ∈ vars) (hxW : .xW ∈ vars) (hyW : .yW ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    evalKRow (coordVec vars P xL xR yS yT xU xV xW yW)
      (encodeRow vars
        [(.xW, kNegTan75_12), (.yW, kOne12), (.px (-4), kTan75_12), (.py (-4), kNegOne12)]) +
      KInt.zero.toReal =
      12 * (yW - (P (-4)) 1 + (2 + Real.sqrt 3) * ((P (-4)) 0 - xW)) := by
  rw [evalKRow_encodeRow_cons hxW, evalKRow_encodeRow_cons hyW,
    evalKRow_encodeRow_cons hx, evalKRow_encodeRow_cons hy, evalKRow_encodeRow_nil]
  simp; ring

private lemma pyOpt_eq_some_inv {k2 : Int} {vy : VarTag} (h : pyOpt k2 = some vy) :
    k2 ≠ -6 ∧ k2 ≠ 6 ∧ vy = VarTag.py k2 := by
  by_cases e1 : k2 = -6
  · subst e1; simp [show pyOpt (-6) = none from rfl] at h
  · by_cases e2 : k2 = 6
    · subst e2; simp [show pyOpt 6 = none from rfl] at h
    · rw [pyOpt_of_ne e1 e2] at h; exact ⟨e1, e2, (Option.some.inj h).symm⟩

/-- Every shared support half-plane and gauge inequality in `buildSupportInequalities` evaluates
nonnegatively when `P` satisfies the normalized base gauge and active `canonicalWedgeCone`
containment conditions. -/
theorem buildSupportInequalities_nonneg {vars : List VarTag} {pts2 : List Int} {P : Int → Plane}
    {hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool}
    {xL xR yS yT xU xV xW yW : ℝ}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (hx : ∀ k2 ∈ pts2, k2 ≠ -6 → .px k2 ∈ vars)
    (hy : ∀ k2 ∈ pts2, k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (hmy0 : hasY0 = true → .py 0 ∈ vars)
    (hmxm : hasXmin6 = true → .px (-12) ∈ vars)
    (hmxp : hasXmax6 = true → .px 12 ∈ vars)
    (hmL : hasL = true → .xL ∈ vars)
    (hmR : hasR = true → .xR ∈ vars)
    (hmS : hasS = true → .px (-12) ∈ vars ∧ .yS ∈ vars)
    (hmT : hasT = true → .px 12 ∈ vars ∧ .yT ∈ vars)
    (hmU : hasU = true → .py 0 ∈ vars ∧ .xU ∈ vars)
    (hmV : hasV = true → .py 0 ∈ vars ∧ .xV ∈ vars)
    (hmW : hasW = true → .xW ∈ vars ∧ .yW ∈ vars)
    (hy_nn : ∀ k2 ∈ pts2, 0 ≤ (P k2) 1)
    (hx3_nn : 6 ∈ pts2 → 0 ≤ (P 6) 0)
    (hy0_bd : hasY0 = true → (∀ k2 ∈ pts2, (P k2) 1 ≤ (P 0) 1) ∧ 0 ≤ (P 0) 1)
    (hxmin6_bd : hasXmin6 = true → ∀ k2 ∈ pts2, (P (-12)) 0 ≤ (P k2) 0)
    (hxmax6_bd : hasXmax6 = true → ∀ k2 ∈ pts2, (P k2) 0 ≤ (P 12) 0)
    (hconeL : hasL = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_L !₂[xL, 0])
    (hconeR : hasR = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_R !₂[xR, 0])
    (hconeS : hasS = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_S !₂[(P (-12)) 0, yS])
    (hconeT : hasT = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_T !₂[(P 12) 0, yT])
    (hconeU : hasU = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_U !₂[xU, (P 0) 1])
    (hconeV : hasV = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_V !₂[xV, (P 0) 1])
    (hconeW : hasW = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_W !₂[xW, yW]) :
    ∀ entry ∈ buildSupportInequalities vars pts2
      hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW,
      0 ≤ evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) entry.1 + entry.2.toReal := by
  have hPn0 : (P (-6)) 0 = 0 := by rw [hPneg6]; rfl
  have hPn1 : (P (-6)) 1 = 0 := by rw [hPneg6]; rfl
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro entry hentry
  change entry ∈ _ ++ _ at hentry; simp only [List.mem_append] at hentry
  rcases hentry with ((((h1 | h2) | h3) | h4) | h5) | h6
  · rcases List.mem_filterMap.mp h1 with ⟨k2, hk, hmap⟩
    rcases Option.mem_map.mp hmap with ⟨vy, hvy, rfl⟩
    obtain ⟨e1, e2, rfl⟩ := pyOpt_eq_some_inv hvy
    rw [evalKRow_encodeRow_cons (hy k2 hk e1 e2), evalKRow_encodeRow_nil]
    simp; linarith [hy_nn k2 hk]
  · split_ifs at h2 with hc; swap; · simp at h2
    simp only [List.mem_singleton] at h2; rw [h2]
    have h6mem : (6 : Int) ∈ pts2 := List.contains_iff_mem.mp hc
    rw [evalKRow_encodeRow_cons (hx 6 h6mem (by omega)), evalKRow_encodeRow_nil]
    simp; linarith [hx3_nn h6mem]
  · split_ifs at h3 with hy0f; · simp at h3
    have hy0 : hasY0 = true := by simpa using hy0f
    rcases List.mem_append.mp h3 with h3a | h3b
    · rcases List.mem_filterMap.mp h3a with ⟨k2, hk, hbind⟩
      cases hpy : pyOpt k2 with
      | none => simp [hpy] at hbind
      | some vy =>
          simp only [hpy, Option.bind_some] at hbind; split_ifs at hbind
          simp only [Option.some.injEq] at hbind; rw [← hbind]
          obtain ⟨e1, e2, rfl⟩ := pyOpt_eq_some_inv hpy
          rw [evalKRow_encodeRow_cons (hmy0 hy0), evalKRow_encodeRow_cons (hy k2 hk e1 e2),
            evalKRow_encodeRow_nil]
          simp; linarith [(hy0_bd hy0).1 k2 hk]
    · simp only [List.mem_singleton] at h3b; rw [h3b, evalKRow_encodeRow_cons (hmy0 hy0),
        evalKRow_encodeRow_nil]
      simp; linarith [(hy0_bd hy0).2]
  · split_ifs at h4 with hxf; · simp at h4
    have hon : hasXmin6 = true := by simpa using hxf
    rcases List.mem_filterMap.mp h4 with ⟨k2, hk, hif⟩
    split_ifs at hif; simp only [Option.some.injEq] at hif; rw [← hif]
    have hbd := hxmin6_bd hon k2 hk
    change 0 ≤ evalKRow _ (encodeRow vars (_ ++ _)) + KInt.zero.toReal
    rw [evalKRow_encodeRow_append, evalKRow_encodeRow_cons (hmxm hon), evalKRow_encodeRow_nil]
    cases hpx : pxOpt k2
    · simp only [evalKRow_encodeRow_nil, toReal_kNegOne12, evalVarTag_px, add_zero,
        KInt.toReal_zero]
      rw [px_eq_zero_of_pxOpt_none hPn0 hpx] at hbd; linarith
    · simp only [evalKRow_encodeRow_px_some (hx k2 hk) hpx, toReal_kNegOne12, evalVarTag_px,
        add_zero, toReal_kOne12, KInt.toReal_zero]
      linarith
  · split_ifs at h5 with hxf; · simp at h5
    have hon : hasXmax6 = true := by simpa using hxf
    rcases List.mem_filterMap.mp h5 with ⟨k2, hk, hif⟩
    split_ifs at hif; simp only [Option.some.injEq] at hif; rw [← hif]
    have hbd := hxmax6_bd hon k2 hk
    change 0 ≤ evalKRow _ (encodeRow vars (_ ++ _)) + KInt.zero.toReal
    rw [evalKRow_encodeRow_append, evalKRow_encodeRow_cons (hmxp hon), evalKRow_encodeRow_nil]
    cases hpx : pxOpt k2
    · simp only [evalKRow_encodeRow_nil, toReal_kOne12, evalVarTag_px, add_zero, KInt.toReal_zero]
      rw [px_eq_zero_of_pxOpt_none hPn0 hpx] at hbd; linarith
    · simp only [evalKRow_encodeRow_px_some (hx k2 hk) hpx, toReal_kOne12, evalVarTag_px,
        add_zero, toReal_kNegOne12, KInt.toReal_zero]
      linarith
  · rcases List.mem_flatMap.mp h6 with ⟨k2, hk, hhp⟩
    simp only [List.mem_append] at hhp
    have heval : ∀ (head : List (VarTag × KInt)) (cx cy : KInt) (rhead : ℝ),
        evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) (encodeRow vars head) = rhead →
        0 ≤ rhead + cx.toReal * (P k2) 0 + cy.toReal * (P k2) 1 →
        ∀ e : List (Nat × KInt) × KInt,
          (∀ (ox oy : Option VarTag), ox = pxOpt k2 → oy = pyOpt k2 →
            e = (encodeRow vars ((head ++ match ox with | some vx => [(vx, cx)] | none => []) ++
              match oy with | some vy => [(vy, cy)] | none => []), KInt.zero)) →
          0 ≤ evalKRow (coordVec vars P xL xR yS yT xU xV xW yW) e.1 + e.2.toReal := by
      intro head cx cy rhead hhead hpos e he
      rw [he (pxOpt k2) (pyOpt k2) rfl rfl]
      change 0 ≤ evalKRow _ (encodeRow vars ((_ ++ _) ++ _)) + KInt.zero.toReal
      rw [evalKRow_encodeRow_append, evalKRow_encodeRow_append, hhead, KInt.toReal_zero, add_zero]
      cases hpx : pxOpt k2 <;> cases hpy : pyOpt k2
      · rw [evalKRow_encodeRow_nil]
        rw [px_eq_zero_of_pxOpt_none hPn0 hpx, py_eq_zero_of_pyOpt_none hPn1 hP6 hpy] at hpos
        linarith
      · rw [evalKRow_encodeRow_nil, evalKRow_encodeRow_py_some (hy k2 hk) hpy]
        rw [px_eq_zero_of_pxOpt_none hPn0 hpx] at hpos
        linarith
      · rw [evalKRow_encodeRow_px_some (hx k2 hk) hpx, evalKRow_encodeRow_nil]
        rw [py_eq_zero_of_pyOpt_none hPn1 hP6 hpy] at hpos
        linarith
      · rw [evalKRow_encodeRow_px_some (hx k2 hk) hpx,
          evalKRow_encodeRow_py_some (hy k2 hk) hpy]
        exact hpos
    rcases hhp with ((((((cL | cR) | cS) | cT) | cU) | cV) | cW)
    · split_ifs at cL with hf; · simp at cL
      have hon : hasL = true := by simpa using hf
      simp only [List.mem_singleton] at cL
      have hc : Real.sqrt 3 * ((P k2) 1 - 0) ≤ (P k2) 0 - xL := (hconeL hon k2 hk).2
      have hmul : 12 * (P k2) 1 ≤ 4 * Real.sqrt 3 * ((P k2) 0 - xL) := by
        linear_combination 4 * Real.sqrt 3 * hc - 4 * (P k2) 1 * hsq3_sq
      refine heval [(.xL, kNegTan30_12)] kTan30_12 kNegOne12 (-4 * Real.sqrt 3 * xL) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmL hon), evalKRow_encodeRow_nil]
        simp only [toReal_kNegTan30_12, evalVarTag_xL, add_zero]
      · simp only [toReal_kTan30_12, toReal_kNegOne12]; linarith
      · rintro _ _ rfl rfl; exact cL
    · split_ifs at cR with hf; · simp at cR
      have hon : hasR = true := by simpa using hf
      simp only [List.mem_singleton] at cR
      have hc : Real.sqrt 3 * ((P k2) 1 - 0) ≤ xR - (P k2) 0 := (hconeR hon k2 hk).2
      have hmul : 12 * (P k2) 1 ≤ 4 * Real.sqrt 3 * (xR - (P k2) 0) := by
        linear_combination 4 * Real.sqrt 3 * hc - 4 * (P k2) 1 * hsq3_sq
      refine heval [(.xR, kTan30_12)] kNegTan30_12 kNegOne12 (4 * Real.sqrt 3 * xR) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmR hon), evalKRow_encodeRow_nil]
        simp only [toReal_kTan30_12, evalVarTag_xR, add_zero]
      · simp only [toReal_kNegTan30_12, toReal_kNegOne12]; linarith
      · rintro _ _ rfl rfl; exact cR
    · split_ifs at cS with hf; · simp at cS
      have hon : hasS = true := by simpa using hf
      simp only [List.mem_singleton] at cS
      have hc : Real.sqrt 3 * ((P k2) 0 - (P (-12)) 0) ≤ yS - (P k2) 1 := (hconeS hon k2 hk).2
      refine heval [(.px (-12), kTan60_12), (.yS, kOne12)] kNegTan60_12 kNegOne12
        (12 * Real.sqrt 3 * (P (-12)) 0 + 12 * yS) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmS hon).1, evalKRow_encodeRow_cons (hmS hon).2,
          evalKRow_encodeRow_nil]
        simp only [toReal_kTan60_12, evalVarTag_px, toReal_kOne12, evalVarTag_yS, add_zero]
      · simp only [toReal_kNegTan60_12, toReal_kNegOne12]; linarith
      · rintro _ _ rfl rfl; exact cS
    · split_ifs at cT with hf; · simp at cT
      have hon : hasT = true := by simpa using hf
      simp only [List.mem_singleton] at cT
      have hc : Real.sqrt 3 * ((P 12) 0 - (P k2) 0) ≤ yT - (P k2) 1 := (hconeT hon k2 hk).2
      refine heval [(.px 12, kNegTan60_12), (.yT, kOne12)] kTan60_12 kNegOne12
        (-12 * Real.sqrt 3 * (P 12) 0 + 12 * yT) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmT hon).1, evalKRow_encodeRow_cons (hmT hon).2,
          evalKRow_encodeRow_nil]
        simp only [toReal_kNegTan60_12, evalVarTag_px, toReal_kOne12, evalVarTag_yT, add_zero]
      · simp only [toReal_kTan60_12, toReal_kNegOne12]; linarith
      · rintro _ _ rfl rfl; exact cT
    · split_ifs at cU with hf; · simp at cU
      have hon : hasU = true := by simpa using hf
      simp only [List.mem_singleton] at cU
      have hc : Real.sqrt 3 * ((P 0) 1 - (P k2) 1) ≤ (P k2) 0 - xU := (hconeU hon k2 hk).2
      have hmul : 12 * ((P 0) 1 - (P k2) 1) ≤ 4 * Real.sqrt 3 * ((P k2) 0 - xU) := by
        linear_combination 4 * Real.sqrt 3 * hc - 4 * ((P 0) 1 - (P k2) 1) * hsq3_sq
      refine heval [(.py 0, kNegOne12), (.xU, kNegTan30_12)] kTan30_12 kOne12
        (-12 * (P 0) 1 + (-4 * Real.sqrt 3) * xU) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmU hon).1, evalKRow_encodeRow_cons (hmU hon).2,
          evalKRow_encodeRow_nil]
        simp only [toReal_kNegOne12, evalVarTag_py, toReal_kNegTan30_12, evalVarTag_xU, add_zero]
      · simp only [toReal_kTan30_12, toReal_kOne12]; linarith
      · rintro _ _ rfl rfl; exact cU
    · split_ifs at cV with hf; · simp at cV
      have hon : hasV = true := by simpa using hf
      simp only [List.mem_singleton] at cV
      have hc : Real.sqrt 3 * ((P 0) 1 - (P k2) 1) ≤ xV - (P k2) 0 := (hconeV hon k2 hk).2
      have hmul : 12 * ((P 0) 1 - (P k2) 1) ≤ 4 * Real.sqrt 3 * (xV - (P k2) 0) := by
        linear_combination 4 * Real.sqrt 3 * hc - 4 * ((P 0) 1 - (P k2) 1) * hsq3_sq
      refine heval [(.py 0, kNegOne12), (.xV, kTan30_12)] kNegTan30_12 kOne12
        (-12 * (P 0) 1 + 4 * Real.sqrt 3 * xV) ?_ ?_ entry ?_
      · rw [evalKRow_encodeRow_cons (hmV hon).1, evalKRow_encodeRow_cons (hmV hon).2,
          evalKRow_encodeRow_nil]
        simp only [toReal_kNegOne12, evalVarTag_py, toReal_kTan30_12, evalVarTag_xV, add_zero]
      · simp only [toReal_kNegTan30_12, toReal_kOne12]; linarith
      · rintro _ _ rfl rfl; exact cV
    · split_ifs at cW with hf; · simp at cW
      have hon : hasW = true := by simpa using hf
      obtain ⟨htan75, hcos75_pos⟩ := sin_deg_75_eq_mul_cos
      have hw1 : Real.sin (deg 75) * ((P k2) 0 - xW) ≤ Real.cos (deg 75) * (yW - (P k2) 1) :=
        (hconeW hon k2 hk).1
      have hw2 : Real.sin (deg 75) * (xW - (P k2) 0) ≤ Real.cos (deg 75) * (yW - (P k2) 1) :=
        (hconeW hon k2 hk).2
      rw [htan75] at hw1 hw2
      have hw1' : (2 + Real.sqrt 3) * ((P k2) 0 - xW) ≤ yW - (P k2) 1 :=
        le_of_mul_le_mul_right (by linarith) hcos75_pos
      have hw2' : (2 + Real.sqrt 3) * (xW - (P k2) 0) ≤ yW - (P k2) 1 :=
        le_of_mul_le_mul_right (by linarith) hcos75_pos
      rcases List.mem_cons.mp cW with cW1 | cW2
      · refine heval [(.xW, kNegTan75_12), (.yW, kOne12)] kTan75_12 kNegOne12
          (-(24 + 12 * Real.sqrt 3) * xW + 12 * yW) ?_ ?_ entry ?_
        · rw [evalKRow_encodeRow_cons (hmW hon).1, evalKRow_encodeRow_cons (hmW hon).2,
            evalKRow_encodeRow_nil]
          simp only [toReal_kNegTan75_12, evalVarTag_xW, toReal_kOne12, evalVarTag_yW, add_zero]
        · simp only [toReal_kTan75_12, toReal_kNegOne12]; ring_nf at *; linarith
        · rintro _ _ rfl rfl; exact cW1
      · simp only [List.mem_singleton] at cW2
        refine heval [(.xW, kTan75_12), (.yW, kOne12)] kNegTan75_12 kNegOne12
          ((24 + 12 * Real.sqrt 3) * xW + 12 * yW) ?_ ?_ entry ?_
        · rw [evalKRow_encodeRow_cons (hmW hon).1, evalKRow_encodeRow_cons (hmW hon).2,
            evalKRow_encodeRow_nil]
          simp only [toReal_kTan75_12, evalVarTag_xW, toReal_kOne12, evalVarTag_yW, add_zero]
        · simp only [toReal_kNegTan75_12, toReal_kNegOne12]; ring_nf at *; linarith
        · rintro _ _ rfl rfl; exact cW2

/-- High-level feasibility and chain-length constructor for any model built via `assembleModel`. -/
theorem assembleModel_feasible (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool)
    (mkEqs : List VarTag → List (List (Nat × KInt)))
    (mkIneqs : List VarTag → List (List (Nat × KInt) × KInt))
    {P : Int → Plane} {xL xR yS yT xU xV xW yW : ℝ}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (hS_var : hasS = true → hasXmin6 = true ∨ (-12 : Int) ∈ pts2)
    (hT_var : hasT = true → hasXmax6 = true ∨ (12 : Int) ∈ pts2)
    (hU_var : hasU = true → hasY0 = true ∨ (0 : Int) ∈ pts2)
    (hV_var : hasV = true → hasY0 = true ∨ (0 : Int) ∈ pts2)
    (hy_nn : ∀ k2 ∈ pts2, 0 ≤ (P k2) 1)
    (hx3_nn : 6 ∈ pts2 → 0 ≤ (P 6) 0)
    (hy0_bd : hasY0 = true → (∀ k2 ∈ pts2, (P k2) 1 ≤ (P 0) 1) ∧ 0 ≤ (P 0) 1)
    (hxmin6_bd : hasXmin6 = true → ∀ k2 ∈ pts2, (P (-12)) 0 ≤ (P k2) 0)
    (hxmax6_bd : hasXmax6 = true → ∀ k2 ∈ pts2, (P k2) 0 ≤ (P 12) 0)
    (hconeL : hasL = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_L !₂[xL, 0])
    (hconeR : hasR = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_R !₂[xR, 0])
    (hconeS : hasS = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_S !₂[(P (-12)) 0, yS])
    (hconeT : hasT = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_T !₂[(P 12) 0, yT])
    (hconeU : hasU = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_U !₂[xU, (P 0) 1])
    (hconeV : hasV = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_V !₂[xV, (P 0) 1])
    (hconeW : hasW = true → ∀ k2 ∈ pts2, P k2 ∈ canonicalWedgeCone .T_W !₂[xW, yW])
    (heqs : ∀ row ∈ mkEqs (buildVarList pts2
        hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW),
      evalKRow (coordVec (buildVarList pts2
        hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW)
        P xL xR yS yT xU xV xW yW) row = 0)
    (hineqs : ∀ entry ∈ mkIneqs (buildVarList pts2
        hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW),
      0 ≤ evalKRow (coordVec (buildVarList pts2
        hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW)
        P xL xR yS yT xU xV xW yW) entry.1 + entry.2.toReal) :
    let vars := buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
    let m := assembleModel pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
      mkEqs mkIneqs
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    ModelFeasible m z ∧ modelChainLength m z = polyChainLength (pts2.map P) := by
  have hflags := flag_mem_buildVarList pts2
    hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
  have hx := fun k2 (hk : k2 ∈ pts2) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
  have hy := fun k2 (hk : k2 ∈ pts2) (hne1 : k2 ≠ -6) (hne2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk hne1 hne2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
  refine ⟨⟨heqs, fun entry hentry ↦ ?_⟩,
    modelChainLength_eq_polyChainLength hPneg6 hP6 hx hy _ _ _ _ _ _ _ _ _ _ _⟩
  rcases List.mem_append.mp hentry with hm | hsupp
  · exact hineqs entry hm
  · exact buildSupportInequalities_nonneg hPneg6 hP6 hx hy
      hflags.1 hflags.2.1 hflags.2.2.1 hflags.2.2.2.1 hflags.2.2.2.2.1
      (fun hS ↦ ⟨(hS_var hS).elim hflags.2.1 (fun hm12 ↦ hx (-12) hm12 (by omega)),
        hflags.2.2.2.2.2.1 hS⟩)
      (fun hT ↦ ⟨(hT_var hT).elim hflags.2.2.1 (fun hm12 ↦ hx 12 hm12 (by omega)),
        hflags.2.2.2.2.2.2.1 hT⟩)
      (fun hU ↦ ⟨(hU_var hU).elim hflags.1 (fun hm0 ↦ hy 0 hm0 (by omega) (by omega)),
        hflags.2.2.2.2.2.2.2.1 hU⟩)
      (fun hV ↦ ⟨(hV_var hV).elim hflags.1 (fun hm0 ↦ hy 0 hm0 (by omega) (by omega)),
        hflags.2.2.2.2.2.2.2.2.1 hV⟩)
      hflags.2.2.2.2.2.2.2.2.2
      hy_nn hx3_nn hy0_bd hxmin6_bd hxmax6_bd
      hconeL hconeR hconeS hconeT hconeU hconeV hconeW entry hsupp

/-- **Row-to-Placement Soundness (`lem:row-audit`)**:
Under the normalized gauge `P (-6) = (0, 0)`, `(P 6) 1 = 0`, all four row families audited across
the `599` certified closed models match their geometric forms:
1. All eight side-incidence equality rows (`rowOnlineL`, `rowOnlineR`, `rowOnlineS`, `rowOnlineT`,
   `rowOnlineWl`, `rowOnlineWr`, `rowOnlineU`, `rowOnlineV`).
2. All six closed escape rows (`rowFarL`, `rowFarR`, `rowFarU`, `rowFarV`, `rowFarWr`, `rowFarWl`)
   evaluating to `12 * (dirDist (X - A) (shortNormalAngle o) - sideB)`.
3. All five recorded delimiter guard rows (`T_{L'}`, `T_{R'}`, `T_T`, `T_S`, `T_{V'}`).
4. The `below_line` closed side-containment row for `P_{-2}` in representative model `1.1b`. -/
theorem row_to_placement_soundness {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (k2 : Int) (hx : k2 ≠ -6 → .px k2 ∈ vars) (hy : k2 ≠ -6 → k2 ≠ 6 → .py k2 ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    ((.xL ∈ vars → evalKRow z (rowOnlineL vars k2) =
        12 * ((Real.sqrt 3 / 3) * ((P k2) 0 - xL) - (P k2) 1)) ∧
      (.xR ∈ vars → evalKRow z (rowOnlineR vars k2) =
        12 * ((Real.sqrt 3 / 3) * (xR - (P k2) 0) - (P k2) 1)) ∧
      (.px (-12) ∈ vars → .yS ∈ vars → evalKRow z (rowOnlineS vars k2) =
        12 * (yS - (P k2) 1 - Real.sqrt 3 * ((P k2) 0 - (P (-12)) 0))) ∧
      (.px 12 ∈ vars → .yT ∈ vars → evalKRow z (rowOnlineT vars k2) =
        12 * (yT - (P k2) 1 - Real.sqrt 3 * ((P 12) 0 - (P k2) 0))) ∧
      (.xW ∈ vars → .yW ∈ vars → evalKRow z (rowOnlineWl vars k2) =
        12 * (yW - (P k2) 1 + (2 + Real.sqrt 3) * ((P k2) 0 - xW))) ∧
      (.xW ∈ vars → .yW ∈ vars → evalKRow z (rowOnlineWr vars k2) =
        12 * (yW - (P k2) 1 - (2 + Real.sqrt 3) * ((P k2) 0 - xW))) ∧
      (.px (-8) ∈ vars → .py (-8) ∈ vars → .py 0 ∈ vars → .xU ∈ vars →
        evalKRow z (rowOnlineU vars) =
          12 * ((P 0) 1 - (P (-8)) 1 - (Real.sqrt 3 / 3) * ((P (-8)) 0 - xU))) ∧
      (.px 8 ∈ vars → .py 8 ∈ vars → .py 0 ∈ vars → .xV ∈ vars →
        evalKRow z (rowOnlineV vars) =
          12 * ((P 0) 1 - (P 8) 1 + (Real.sqrt 3 / 3) * ((P 8) 0 - xV)))) ∧
    ((.xL ∈ vars → evalKRow z (rowFarL vars k2).1 + (rowFarL vars k2).2.toReal =
        12 * (dirDist (P k2 - !₂[xL, 0]) (shortNormalAngle .T_L) - sideB)) ∧
      (.xR ∈ vars → evalKRow z (rowFarR vars k2).1 + (rowFarR vars k2).2.toReal =
        12 * (dirDist (P k2 - !₂[xR, 0]) (shortNormalAngle .T_R) - sideB)) ∧
      (.px 10 ∈ vars → .py 10 ∈ vars → .py 0 ∈ vars → .xU ∈ vars →
        evalKRow z (rowFarU vars).1 + (rowFarU vars).2.toReal =
          12 * (dirDist (P 10 - !₂[xU, (P 0) 1]) (shortNormalAngle .T_U) - sideB)) ∧
      (.px (-10) ∈ vars → .py (-10) ∈ vars → .py 0 ∈ vars → .xV ∈ vars →
        evalKRow z (rowFarV vars).1 + (rowFarV vars).2.toReal =
          12 * (dirDist (P (-10) - !₂[xV, (P 0) 1]) (shortNormalAngle .T_V) - sideB)) ∧
      (.xW ∈ vars → .yW ∈ vars → evalKRow z (rowFarWr vars k2).1 + (rowFarWr vars k2).2.toReal =
        12 * (dirDist (P k2 - !₂[xW, yW]) (shortNormalAngle .T_W) - sideB)) ∧
      (.xW ∈ vars → .yW ∈ vars → evalKRow z (rowFarWl vars k2).1 + (rowFarWl vars k2).2.toReal =
        12 * (dirDist (P k2 - !₂[xW, yW]) (shortNormalAngle .T_W') - sideB))) ∧
    ((.px 12 ∈ vars → .xL ∈ vars →
        evalKRow z (encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)]) + kNegB12.toReal =
          12 * (dirDist (P 12 - !₂[xL, 0]) (shortNormalAngle .T_L') - sideB)) ∧
      (.xR ∈ vars → .px (-12) ∈ vars →
        evalKRow z (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal =
          12 * (dirDist (P (-12) - !₂[xR, 0]) (shortNormalAngle .T_R') - sideB)) ∧
      (.yT ∈ vars →
        evalKRow z (encodeRow vars [(.yT, kOne12)]) + kNegB12.toReal =
          12 * (dirDist (P 6 - !₂[(P 12) 0, yT]) (shortNormalAngle .T_T) - sideB)) ∧
      (.yS ∈ vars →
        evalKRow z (encodeRow vars [(.yS, kOne12)]) + kNegB12.toReal =
          12 * (dirDist (P 6 - !₂[(P (-12)) 0, yS]) (shortNormalAngle .T_S) - sideB)) ∧
      (.xV ∈ vars → .px (-12) ∈ vars →
        evalKRow z (encodeRow vars [(.xV, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal =
          12 * (dirDist (P (-12) - !₂[xV, (P 0) 1]) (shortNormalAngle .T_V') - sideB))) ∧
    (.px (-4) ∈ vars → .py (-4) ∈ vars → .xW ∈ vars → .yW ∈ vars →
      evalKRow z (encodeRow vars
        [(.xW, kNegTan75_12), (.yW, kOne12), (.px (-4), kTan75_12), (.py (-4), kNegOne12)]) +
        KInt.zero.toReal =
        12 * (yW - (P (-4)) 1 + (2 + Real.sqrt 3) * ((P (-4)) 0 - xW))) :=
  ⟨⟨fun hL ↦ evalKRow_rowOnlineL hPneg6 hP6 hx hy hL _ _ _ _ _ _ _ _,
    fun hR ↦ evalKRow_rowOnlineR hPneg6 hP6 hx hy hR _ _ _ _ _ _ _ _,
    fun hxm hS ↦ evalKRow_rowOnlineS hPneg6 hP6 hx hy hxm hS _ _ _ _ _ _ _ _,
    fun hxp hT ↦ evalKRow_rowOnlineT hPneg6 hP6 hx hy hxp hT _ _ _ _ _ _ _ _,
    fun hxW hyW ↦ evalKRow_rowOnlineWl hPneg6 hP6 hx hy hxW hyW _ _ _ _ _ _ _ _,
    fun hxW hyW ↦ evalKRow_rowOnlineWr hPneg6 hP6 hx hy hxW hyW _ _ _ _ _ _ _ _,
    fun h1 h2 h3 h4 ↦ evalKRow_rowOnlineU h1 h2 h3 h4 _ _ _ _ _ _ _ _,
    fun h1 h2 h3 h4 ↦ evalKRow_rowOnlineV h1 h2 h3 h4 _ _ _ _ _ _ _ _⟩,
   ⟨fun hL ↦ evalKRow_rowFarL hPneg6 hP6 hx hy hL _ _ _ _ _ _ _ _,
    fun hR ↦ evalKRow_rowFarR hPneg6 hP6 hx hy hR _ _ _ _ _ _ _ _,
    fun h1 h2 h3 h4 ↦ evalKRow_rowFarU h1 h2 h3 h4 _ _ _ _ _ _ _ _,
    fun h1 h2 h3 h4 ↦ evalKRow_rowFarV h1 h2 h3 h4 _ _ _ _ _ _ _ _,
    fun hxW hyW ↦ evalKRow_rowFarWr hPneg6 hP6 hx hy hxW hyW _ _ _ _ _ _ _ _,
    fun hxW hyW ↦ evalKRow_rowFarWl hPneg6 hP6 hx hy hxW hyW _ _ _ _ _ _ _ _⟩,
   evalKRow_delimiter_guards hP6 xL xR yS yT xU xV xW yW,
   fun h1 h2 h3 h4 ↦ evalKRow_belowLine11b h1 h2 h3 h4 _ _ _ _ _ _ _ _⟩

/-- Exact model dimensions (`numVars`, `segments`, `eqs12`, `ineqs12`) for
`buildBranchModel .case11b`, verifying all `23` variables (including `xW, yW`) and `94`
inequality rows are present. -/
theorem buildBranchModel_case11b_dims :
    (buildBranchModel .case11b).numVars = 23 ∧
      (buildBranchModel .case11b).segments.length = 9 ∧
      (buildBranchModel .case11b).eqs12.length = 5 ∧
      (buildBranchModel .case11b).ineqs12.length = 94 := by
  decide

/-- Exact model dimensions (`numVars`, `segments`, `eqs12`, `ineqs12`) for
`buildBranchModel .case11c`, verifying all `23` variables (including `xW, yW`) and `95`
inequality rows are present. -/
theorem buildBranchModel_case11c_dims :
    (buildBranchModel .case11c).numVars = 23 ∧
      (buildBranchModel .case11c).segments.length = 9 ∧
      (buildBranchModel .case11c).eqs12.length = 6 ∧
      (buildBranchModel .case11c).ineqs12.length = 95 := by
  decide

private lemma case11bc_core_eval_aux {vars : List VarTag} {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (hxm2 : .px (-2) ∈ vars) (hym2 : .py (-2) ∈ vars) (hx2 : .px 2 ∈ vars) (hy2 : .py 2 ∈ vars)
    (hxm4 : .px (-4) ∈ vars) (hym4 : .py (-4) ∈ vars) (hx4 : .px 4 ∈ vars) (hy4 : .py 4 ∈ vars)
    (hxm : .px (-12) ∈ vars) (hxp : .px 12 ∈ vars)
    (hL : .xL ∈ vars) (hR : .xR ∈ vars) (hS : .yS ∈ vars) (hT : .yT ∈ vars)
    (xL xR yS yT xU xV xW yW : ℝ) :
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    (evalKRow z (rowOnlineL vars (-2)) =
       12 * ((Real.sqrt 3 / 3) * ((P (-2)) 0 - xL) - (P (-2)) 1) ∧
     evalKRow z (rowOnlineR vars 2) =
       12 * ((Real.sqrt 3 / 3) * (xR - (P 2) 0) - (P 2) 1) ∧
     evalKRow z (rowOnlineT vars (-4)) =
       12 * (yT - (P (-4)) 1 - Real.sqrt 3 * ((P 12) 0 - (P (-4)) 0)) ∧
     evalKRow z (rowOnlineS vars 4) =
       12 * (yS - (P 4) 1 - Real.sqrt 3 * ((P 4) 0 - (P (-12)) 0))) ∧
    (evalKRow z (encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)]) + kNegB12.toReal =
       12 * (dirDist (P 12 - !₂[xL, 0]) (shortNormalAngle .T_L') - sideB) ∧
     evalKRow z (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)]) + kNegB12.toReal =
       12 * (dirDist (P (-12) - !₂[xR, 0]) (shortNormalAngle .T_R') - sideB) ∧
     evalKRow z (encodeRow vars [(.yT, kOne12)]) + kNegB12.toReal =
       12 * (dirDist (P 6 - !₂[(P 12) 0, yT]) (shortNormalAngle .T_T) - sideB) ∧
     evalKRow z (encodeRow vars [(.yS, kOne12)]) + kNegB12.toReal =
       12 * (dirDist (P 6 - !₂[(P (-12)) 0, yS]) (shortNormalAngle .T_S) - sideB) ∧
     evalKRow z (rowFarR vars (-4)).1 + (rowFarR vars (-4)).2.toReal =
       12 * (dirDist (P (-4) - !₂[xR, 0]) (shortNormalAngle .T_R) - sideB) ∧
     evalKRow z (rowFarL vars 4).1 + (rowFarL vars 4).2.toReal =
       12 * (dirDist (P 4 - !₂[xL, 0]) (shortNormalAngle .T_L) - sideB)) := by
  have hg := evalKRow_delimiter_guards (vars := vars) (P := P) hP6 xL xR yS yT xU xV xW yW
  exact ⟨⟨evalKRow_rowOnlineL hPneg6 hP6 (fun _ ↦ hxm2) (fun _ _ ↦ hym2) hL _ _ _ _ _ _ _ _,
      evalKRow_rowOnlineR hPneg6 hP6 (fun _ ↦ hx2) (fun _ _ ↦ hy2) hR _ _ _ _ _ _ _ _,
      evalKRow_rowOnlineT hPneg6 hP6 (fun _ ↦ hxm4) (fun _ _ ↦ hym4) hxp hT _ _ _ _ _ _ _ _,
      evalKRow_rowOnlineS hPneg6 hP6 (fun _ ↦ hx4) (fun _ _ ↦ hy4) hxm hS _ _ _ _ _ _ _ _⟩,
    ⟨hg.1 hxp hL, hg.2.1 hR hxm, hg.2.2.1 hT, hg.2.2.2.1 hS,
      evalKRow_rowFarR hPneg6 hP6 (fun _ ↦ hxm4) (fun _ _ ↦ hym4) hR _ _ _ _ _ _ _ _,
      evalKRow_rowFarL hPneg6 hP6 (fun _ ↦ hx4) (fun _ _ ↦ hy4) hL _ _ _ _ _ _ _ _⟩⟩

private lemma case11b_belowRow_mem :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]
    let vars := buildVarList pts false true true true true true true false false true
    (encodeRow vars
      [(.xW, kNegTan75_12), (.yW, kOne12), (.px (-4), kTan75_12), (.py (-4), kNegOne12)],
      KInt.zero) ∈ (buildBranchModel .case11b).ineqs12 := by
  intro pts vars
  refine List.mem_append_right _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨-4, by decide, ?_⟩))
  have hpx : pxOpt (-4) = some (.px (-4)) := rfl
  have hpy : pyOpt (-4) = some (.py (-4)) := rfl
  change _ ∈ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++
    (if (!true) = true then [] else
      [(encodeRow vars ([(.xW, kNegTan75_12), (.yW, kOne12)] ++
          (match pxOpt (-4) with | some vx => [(vx, kTan75_12)] | none => []) ++
          (match pyOpt (-4) with | some vy => [(vy, kNegOne12)] | none => [])), KInt.zero),
       (encodeRow vars ([(.xW, kTan75_12), (.yW, kOne12)] ++
          (match pxOpt (-4) with | some vx => [(vx, kNegTan75_12)] | none => []) ++
          (match pyOpt (-4) with | some vy => [(vy, kNegOne12)] | none => [])), KInt.zero)])
  rw [hpx, hpy]
  simp only [List.mem_append]
  exact Or.inr (by rw [ite_eq_right_iff.mpr (by decide)]; exact List.mem_cons_self)

private lemma case11b_eqs12_eq :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]
    let vars := buildVarList pts false true true true true true true false false true
    (buildBranchModel .case11b).eqs12 =
      [rowOnlineL vars (-2), rowOnlineR vars 2, rowOnlineT vars (-4), rowOnlineS vars 4,
        rowOnlineWl vars (-13)] := rfl

private lemma case11b_ineqs12_take7 :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]
    let vars := buildVarList pts false true true true true true true false false true
    (buildBranchModel .case11b).ineqs12.take 7 =
      [(encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
       (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
       (encodeRow vars [(.yT, kOne12)], kNegB12),
       (encodeRow vars [(.yS, kOne12)], kNegB12),
       rowFarR vars (-4), rowFarL vars 4, rowFarWr vars 7] := by
  intro pts vars; exact List.take_left' (i := 7) (by rfl)

/-- Unguarded row-to-placement soundness instantiation for representative closed model
`buildBranchModel .case11b`: `.xW, .yW` belong unconditionally to the variable table, all five
equality rows and seven escape/guard rows match their canonical placement formulas, and the
`below_line` wedge-side containment row for `P (-4)` appears explicitly in `ineqs12`. -/
theorem case11b_row_to_placement_soundness {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (xL xR yS yT xU xV xW yW : ℝ) :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]
    let vars := buildVarList pts false true true true true true true false false true
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    let belowRow := (encodeRow vars
      [(.xW, kNegTan75_12), (.yW, kOne12), (.px (-4), kTan75_12), (.py (-4), kNegOne12)],
      KInt.zero)
    .xW ∈ vars ∧ .yW ∈ vars ∧
    (buildBranchModel .case11b).eqs12.map (evalKRow z) =
      [12 * ((Real.sqrt 3 / 3) * ((P (-2)) 0 - xL) - (P (-2)) 1),
       12 * ((Real.sqrt 3 / 3) * (xR - (P 2) 0) - (P 2) 1),
       12 * (yT - (P (-4)) 1 - Real.sqrt 3 * ((P 12) 0 - (P (-4)) 0)),
       12 * (yS - (P 4) 1 - Real.sqrt 3 * ((P 4) 0 - (P (-12)) 0)),
       12 * (yW - (P (-13)) 1 + (2 + Real.sqrt 3) * ((P (-13)) 0 - xW))] ∧
    ((buildBranchModel .case11b).ineqs12.take 7).map
        (fun e ↦ evalKRow z e.1 + e.2.toReal) =
      [12 * (dirDist (P 12 - !₂[xL, 0]) (shortNormalAngle .T_L') - sideB),
       12 * (dirDist (P (-12) - !₂[xR, 0]) (shortNormalAngle .T_R') - sideB),
       12 * (dirDist (P 6 - !₂[(P 12) 0, yT]) (shortNormalAngle .T_T) - sideB),
       12 * (dirDist (P 6 - !₂[(P (-12)) 0, yS]) (shortNormalAngle .T_S) - sideB),
       12 * (dirDist (P (-4) - !₂[xR, 0]) (shortNormalAngle .T_R) - sideB),
       12 * (dirDist (P 4 - !₂[xL, 0]) (shortNormalAngle .T_L) - sideB),
       12 * (dirDist (P 7 - !₂[xW, yW]) (shortNormalAngle .T_W) - sideB)] ∧
    belowRow ∈ (buildBranchModel .case11b).ineqs12 ∧
    evalKRow z belowRow.1 + belowRow.2.toReal =
      12 * (yW - (P (-4)) 1 + (2 + Real.sqrt 3) * ((P (-4)) 0 - xW)) := by
  intro pts vars z belowRow
  have hfl := flag_mem_buildVarList pts false true true true true true true false false true
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne false true true true true true true false false true
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 false true true true true true true false false true
  obtain ⟨hmWx, hmWy⟩ := hfl.2.2.2.2.2.2.2.2.2 rfl
  have hcore := case11bc_core_eval_aux hPneg6 hP6
    (hx (-2) (by decide) (by omega)) (hy (-2) (by decide) (by omega) (by omega))
    (hx 2 (by decide) (by omega)) (hy 2 (by decide) (by omega) (by omega))
    (hx (-4) (by decide) (by omega)) (hy (-4) (by decide) (by omega) (by omega))
    (hx 4 (by decide) (by omega)) (hy 4 (by decide) (by omega) (by omega))
    (hfl.2.1 rfl) (hfl.2.2.1 rfl) (hfl.2.2.2.1 rfl) (hfl.2.2.2.2.1 rfl)
    (hfl.2.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.2.1 rfl) xL xR yS yT xU xV xW yW
  rw [case11b_eqs12_eq, case11b_ineqs12_take7]
  refine ⟨hmWx, hmWy, ?_, ?_, ?_, ?_⟩
  · have h5 := evalKRow_rowOnlineWl (vars := vars) hPneg6 hP6
      (fun _ ↦ hx (-13) (by decide) (by omega))
      (fun _ _ ↦ hy (-13) (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨hcore.1.1, hcore.1.2.1, hcore.1.2.2.1, hcore.1.2.2.2, h5⟩
  · have h7 := evalKRow_rowFarWr (vars := vars) hPneg6 hP6
      (fun _ ↦ hx 7 (by decide) (by omega)) (fun _ _ ↦ hy 7 (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
      hcore.2.2.2.2.2.2, h7⟩
  · exact case11b_belowRow_mem
  · dsimp only [belowRow]
    exact evalKRow_belowLine11b (hx (-4) (by decide) (by omega))
      (hy (-4) (by decide) (by omega) (by omega)) hmWx hmWy xL xR yS yT xU xV xW yW

private lemma case11c_eqs12_eq :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 12, 13]
    let vars := buildVarList pts false true true true true true true false false true
    (buildBranchModel .case11c).eqs12 =
      [rowOnlineL vars (-2), rowOnlineR vars 2, rowOnlineT vars (-4), rowOnlineS vars 4,
        rowOnlineWl vars (-13), rowOnlineWr vars 13] := rfl

private lemma case11c_ineqs12_take8 :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 12, 13]
    let vars := buildVarList pts false true true true true true true false false true
    (buildBranchModel .case11c).ineqs12.take 8 =
      [(encodeRow vars [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
       (encodeRow vars [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
       (encodeRow vars [(.yT, kOne12)], kNegB12),
       (encodeRow vars [(.yS, kOne12)], kNegB12),
       rowFarR vars (-4), rowFarL vars 4, rowFarWl vars (-13), rowFarWr vars 13] := by
  intro pts vars; exact List.take_left' (i := 8) (by rfl)

/-- Unguarded row-to-placement soundness instantiation for representative closed model
`buildBranchModel .case11c`: `.xW, .yW` belong unconditionally to the variable table, and all six
equality rows (including `rowOnlineWl (-13)` and `rowOnlineWr 13`) and all eight escape/guard rows
(including `rowFarWl (-13)` and `rowFarWr 13`) match their canonical placement formulas without any
variable-presence guard. -/
theorem case11c_row_to_placement_soundness {P : Int → Plane}
    (hPneg6 : P (-6) = !₂[0, 0]) (hP6 : (P 6) 1 = 0)
    (xL xR yS yT xU xV xW yW : ℝ) :
    let pts : List Int := [-13, -12, -6, -4, -2, 2, 4, 6, 12, 13]
    let vars := buildVarList pts false true true true true true true false false true
    let z := coordVec vars P xL xR yS yT xU xV xW yW
    .xW ∈ vars ∧ .yW ∈ vars ∧
    (buildBranchModel .case11c).eqs12.map (evalKRow z) =
      [12 * ((Real.sqrt 3 / 3) * ((P (-2)) 0 - xL) - (P (-2)) 1),
       12 * ((Real.sqrt 3 / 3) * (xR - (P 2) 0) - (P 2) 1),
       12 * (yT - (P (-4)) 1 - Real.sqrt 3 * ((P 12) 0 - (P (-4)) 0)),
       12 * (yS - (P 4) 1 - Real.sqrt 3 * ((P 4) 0 - (P (-12)) 0)),
       12 * (yW - (P (-13)) 1 + (2 + Real.sqrt 3) * ((P (-13)) 0 - xW)),
       12 * (yW - (P 13) 1 - (2 + Real.sqrt 3) * ((P 13) 0 - xW))] ∧
    ((buildBranchModel .case11c).ineqs12.take 8).map
        (fun e ↦ evalKRow z e.1 + e.2.toReal) =
      [12 * (dirDist (P 12 - !₂[xL, 0]) (shortNormalAngle .T_L') - sideB),
       12 * (dirDist (P (-12) - !₂[xR, 0]) (shortNormalAngle .T_R') - sideB),
       12 * (dirDist (P 6 - !₂[(P 12) 0, yT]) (shortNormalAngle .T_T) - sideB),
       12 * (dirDist (P 6 - !₂[(P (-12)) 0, yS]) (shortNormalAngle .T_S) - sideB),
       12 * (dirDist (P (-4) - !₂[xR, 0]) (shortNormalAngle .T_R) - sideB),
       12 * (dirDist (P 4 - !₂[xL, 0]) (shortNormalAngle .T_L) - sideB),
       12 * (dirDist (P (-13) - !₂[xW, yW]) (shortNormalAngle .T_W') - sideB),
       12 * (dirDist (P 13 - !₂[xW, yW]) (shortNormalAngle .T_W) - sideB)] := by
  intro pts vars z
  have hfl := flag_mem_buildVarList pts false true true true true true true false false true
  have hx := fun k2 (hk : k2 ∈ pts) (hne : k2 ≠ -6) ↦
    px_mem_buildVarList hk hne false true true true true true true false false true
  have hy := fun k2 (hk : k2 ∈ pts) (e1 : k2 ≠ -6) (e2 : k2 ≠ 6) ↦
    py_mem_buildVarList hk e1 e2 false true true true true true true false false true
  obtain ⟨hmWx, hmWy⟩ := hfl.2.2.2.2.2.2.2.2.2 rfl
  have hcore := case11bc_core_eval_aux hPneg6 hP6
    (hx (-2) (by decide) (by omega)) (hy (-2) (by decide) (by omega) (by omega))
    (hx 2 (by decide) (by omega)) (hy 2 (by decide) (by omega) (by omega))
    (hx (-4) (by decide) (by omega)) (hy (-4) (by decide) (by omega) (by omega))
    (hx 4 (by decide) (by omega)) (hy 4 (by decide) (by omega) (by omega))
    (hfl.2.1 rfl) (hfl.2.2.1 rfl) (hfl.2.2.2.1 rfl) (hfl.2.2.2.2.1 rfl)
    (hfl.2.2.2.2.2.1 rfl) (hfl.2.2.2.2.2.2.1 rfl) xL xR yS yT xU xV xW yW
  rw [case11c_eqs12_eq, case11c_ineqs12_take8]
  refine ⟨hmWx, hmWy, ?_, ?_⟩
  · have h5 := evalKRow_rowOnlineWl (vars := vars) hPneg6 hP6
      (fun _ ↦ hx (-13) (by decide) (by omega))
      (fun _ _ ↦ hy (-13) (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    have h6 := evalKRow_rowOnlineWr (vars := vars) hPneg6 hP6
      (fun _ ↦ hx 13 (by decide) (by omega)) (fun _ _ ↦ hy 13 (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨hcore.1.1, hcore.1.2.1, hcore.1.2.2.1, hcore.1.2.2.2, h5, h6⟩
  · have h7 := evalKRow_rowFarWl (vars := vars) hPneg6 hP6
      (fun _ ↦ hx (-13) (by decide) (by omega))
      (fun _ _ ↦ hy (-13) (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    have h8 := evalKRow_rowFarWr (vars := vars) hPneg6 hP6
      (fun _ ↦ hx 13 (by decide) (by omega)) (fun _ _ ↦ hy 13 (by decide) (by omega) (by omega))
      hmWx hmWy xL xR yS yT xU xV xW yW
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
      hcore.2.2.2.2.2.2, h7, h8⟩

end Papers.arxiv_2606_14625
