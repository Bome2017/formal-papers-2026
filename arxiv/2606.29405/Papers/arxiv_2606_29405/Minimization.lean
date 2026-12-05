module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna D'Agostino, Andrea Paradiso,
   "Finite-State Transducers in the Wheeler Setting", arXiv:2606.29405,
   https://arxiv.org/abs/2606.29405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29405.Closure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Minimization and Machine-Independent Characterization of Wheeler Transducers

This module formalizes Section 3.2 (`main.tex:677-829`) of
*Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`):

## Main definitions

- `convexSyntacticCongr`, `convexSyntacticSetoid`, `convexSyntacticClass`: the convex syntactic
  congruence `~_f^c` on `Pref(dom(f))` and its equivalence classes `[α]_f^c` (`main.tex:691-700`).

## Main results

- `convexSyntacticCongr_equivalence`, `convexSyntacticClass_convex`: `~_f^c` is an equivalence
  relation with co-lexicographically convex classes (`rem:eq_convex`, `main.tex:703-708`).
- `isColexPiecewiseMonotoneOn_output_iff_fHat`, `isColexPiecewiseMonotoneOn_fHat_iff_compute`:
  piecewise monotonicity equivalence between `ω(s, ·)`, `f̂`, and `f` on each `I_q`
  (`rem:eq_convex`, `main.tex:709-716`).
- `convexSyntacticCongr_right_invariant`: right-invariance of `~_f^c` (`lem:right_invariance`,
  `main.tex:721-743`).
- `IsWheelerFunction.finite_convexSyntacticQuotient_and_piecewiseMonotone`: necessity of finite
  index of `~_f^c` and classwise piecewise monotonicity of `f̂` (`lem:Wheeler_versus_finite`,
  `main.tex:748-765`).
- `isWheelerFunction_of_finite_convexSyntacticQuotient`: sufficiency (`lem:finite_versus_Wheeler`,
  `main.tex:768-790`).
- `isWheelerFunction_iff_convexSyntacticCongr`: Myhill–Nerode characterization of Wheeler
  functions (`thm:subseq_wheeler_finite_index`, `main.tex:794-795`).
- `isWheelerFunction_iff_monotone_eventually_syntactic_and_piecewiseMonotone`: machine-independent
  characterization of Wheeler functions among subsequential functions (`transducerFree`,
  `main.tex:800-829`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v w

/-! ### Convex Syntactic Congruence `~_f^c` (`main.tex:691-717`) -/

/-- Definition (`main.tex:691-700`): the convex syntactic congruence `u ~_f^c v` on `Pref(dom(f))`,
requiring `[u, v]± ⊆ [u]_f` and piecewise monotonicity of `f̂` over `[u, v]±`. -/
def convexSyntacticCongr {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) (u v : List α) : Prop :=
  (∀ w ∈ colexUIcc (prefSet (partDom f)) u v, syntacticCongr f u w) ∧
  IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) (colexUIcc (prefSet (partDom f)) u v)

/-- Equivalence class `[u]_f^c = {w ∈ Pref(dom(f)) | u ~_f^c w}`. -/
def convexSyntacticClass {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) (u : List α) : Set (List α) :=
  {w ∈ prefSet (partDom f) | convexSyntacticCongr f u w}

section ConvexSyntactic

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

theorem convexSyntacticCongr_iff {f : List α → Option (List β)} {u v : List α} :
    convexSyntacticCongr f u v ↔
      (∀ w ∈ colexUIcc (prefSet (partDom f)) u v, syntacticCongr f u w) ∧
      IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) (colexUIcc (prefSet (partDom f)) u v) :=
  Iff.rfl

theorem mem_convexSyntacticClass {f : List α → Option (List β)} {u w : List α} :
    w ∈ convexSyntacticClass f u ↔ w ∈ prefSet (partDom f) ∧ convexSyntacticCongr f u w := Iff.rfl

theorem convexSyntacticCongr_syntactic {f : List α → Option (List β)} {u v : List α}
    (hv : v ∈ prefSet (partDom f)) (h : convexSyntacticCongr f u v) :
    syntacticCongr f u v :=
  h.1 v (right_mem_colexUIcc hv)

private theorem colexUIcc_convex {P : Set (List α)} (u v : List α) :
    IsColexConvexIn P (colexUIcc P u v) := by
  rw [isColexConvexIn_iff]
  refine ⟨fun _ hw ↦ (mem_colexUIcc.mp hw).1, fun x hx y hy z hz hxz hzy ↦ ?_⟩
  have hx' := mem_colexUIcc.mp hx
  have hy' := mem_colexUIcc.mp hy
  rw [mem_colexUIcc]
  refine ⟨hz, ?_⟩
  rcases colexLE_total u v with huv | hvu
  · left
    have hux : colexLE u x := by
      rcases hx'.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact colexLE_trans huv h1
    have hyv : colexLE y v := by
      rcases hy'.2 with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact colexLE_trans h2 huv
    exact ⟨colexLE_trans hux hxz, colexLE_trans hzy hyv⟩
  · right
    have hvx : colexLE v x := by
      rcases hx'.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact colexLE_trans hvu h1
      · exact h1
    have hyu : colexLE y u := by
      rcases hy'.2 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact colexLE_trans h2 hvu
      · exact h2
    exact ⟨colexLE_trans hvx hxz, colexLE_trans hzy hyu⟩

/-- Remark `rem:eq_convex` (`main.tex:703-707`): `~_f^c` is an equivalence relation on
`Pref(dom(f))`. -/
theorem convexSyntacticCongr_equivalence (f : List α → Option (List β)) :
    Equivalence (fun u v : prefSet (partDom f) ↦ convexSyntacticCongr f u.1 v.1) := by
  let P := prefSet (partDom f)
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hsing : colexUIcc P u.1 u.1 = {u.1} := by
      ext w
      rw [mem_colexUIcc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact colexLE_antisymm h2 h1
      · rintro rfl
        exact ⟨u.2, Or.inl ⟨colexLE_refl _, colexLE_refl _⟩⟩
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · rw [hsing, Set.mem_singleton_iff] at hw
      rw [hw]
      exact syntacticCongr_refl f u.1
    · rw [hsing]
      exact isColexPiecewiseMonotoneOn_singleton _ u.1
  · intro u v ⟨h1, h2⟩
    have huv : syntacticCongr f u.1 v.1 := h1 v.1 (right_mem_colexUIcc v.2)
    have hcomm : colexUIcc P v.1 u.1 = colexUIcc P u.1 v.1 := by
      ext w; exact mem_colexUIcc_comm
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · rw [hcomm] at hw
      exact syntacticCongr_trans (syntacticCongr_symm huv) (h1 w hw)
    · rw [hcomm]
      exact h2
  · intro u v x ⟨h1, hpm1⟩ ⟨h2, hpm2⟩
    have huv : syntacticCongr f u.1 v.1 := h1 v.1 (right_mem_colexUIcc v.2)
    have hsub : colexUIcc P u.1 x.1 ⊆ colexUIcc P u.1 v.1 ∪ colexUIcc P v.1 x.1 :=
      colexUIcc_subset_union u.1 v.1 x.1
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · rcases hsub hw with hw1 | hw2
      · exact h1 w hw1
      · exact syntacticCongr_trans huv (h2 w hw2)
    · exact (hpm1.union_convex (colexUIcc_convex u.1 v.1) (colexUIcc_convex v.1 x.1) hpm2).subset
        hsub

/-- Setoid of the convex syntactic congruence `~_f^c` on `Pref(dom(f))`. -/
def convexSyntacticSetoid (f : List α → Option (List β)) : Setoid (prefSet (partDom f)) where
  r u v := convexSyntacticCongr f u.1 v.1
  iseqv := convexSyntacticCongr_equivalence f

/-- Remark `rem:eq_convex` (`main.tex:707`): every `~_f^c`-class `[u]_f^c` is co-lexicographically
convex in `Pref(dom(f))`. -/
theorem convexSyntacticClass_convex (f : List α → Option (List β)) {u : List α}
    (hu : u ∈ prefSet (partDom f)) :
    IsColexConvexIn (prefSet (partDom f)) (convexSyntacticClass f u) := by
  let P := prefSet (partDom f)
  rw [isColexConvexIn_iff]
  refine ⟨fun _ hw ↦ hw.1, fun x hx y hy z hz hxz hzy ↦ ⟨hz, ?_⟩⟩
  have hxy : convexSyntacticCongr f x y :=
    (convexSyntacticCongr_equivalence f).trans (x := ⟨x, hx.1⟩) (y := ⟨u, hu⟩) (z := ⟨y, hy.1⟩)
      ((convexSyntacticCongr_equivalence f).symm (x := ⟨u, hu⟩) (y := ⟨x, hx.1⟩) hx.2) hy.2
  have hxz_sub : colexUIcc P x z ⊆ colexUIcc P x y := by
    intro w hw
    have hw0 := mem_colexUIcc.mp hw
    rw [mem_colexUIcc]
    refine ⟨hw0.1, ?_⟩
    rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, colexLE_trans h2 hzy⟩
    · exact Or.inl ⟨colexLE_trans hxz h1, colexLE_trans h2 (colexLE_trans hxz hzy)⟩
  have hxz_rel : convexSyntacticCongr f x z :=
    ⟨fun w hw ↦ hxy.1 w (hxz_sub hw), hxy.2.subset hxz_sub⟩
  exact (convexSyntacticCongr_equivalence f).trans (x := ⟨u, hu⟩) (y := ⟨x, hx.1⟩) (z := ⟨z, hz⟩)
    hx.2 hxz_rel

/-- Remark `rem:eq_convex` (`main.tex:714-716`, first equivalence): on any co-accessible state `q`
of a transducer `T`, `ω(s, ·)` is piecewise monotone on `I_q` iff `f̂` is piecewise monotone on
`I_q`. -/
theorem isColexPiecewiseMonotoneOn_output_iff_fHat {Q : Type w}
    (T : SubsequentialTransducer α β Q) {q : Q}
    (hsub : T.toPartialDFA.reachSet q ⊆ prefSet (partDom T.compute)) :
    IsColexPiecewiseMonotoneOn T.output (T.toPartialDFA.reachSet q) ↔
      IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat T.compute w)) (T.toPartialDFA.reachSet q) := by
  rw [← isColexPiecewiseMonotoneOn_append_right_iff (stateLcp T q)]
  have hcongr : ∀ w ∈ T.toPartialDFA.reachSet q,
      (T.output w).map (· ++ stateLcp T q) = some (fHat T.compute w) := by
    intro w hw
    have hev : T.toPartialDFA.eval w = some q := PartialDFA.mem_reachSet.mp hw
    rw [← T.runFrom_start_fst_eq_eval] at hev
    cases hr : T.runFrom T.start w with
    | none => simp [hr] at hev
    | some p =>
      rcases p with ⟨q', out⟩
      simp only [hr, Option.map_some, Option.some.injEq] at hev
      subst hev
      have hout : T.output w = some out := by
        rw [T.output_eq_outFrom, T.outFrom_eq_map_snd, hr]; rfl
      rw [hout, Option.map_some, fHat_compute_eq_output_append T hr (hsub hw)]
  exact ⟨fun h ↦ h.congr hcongr, fun h ↦ h.congr fun w hw ↦ (hcongr w hw).symm⟩

/-- Remark `rem:eq_convex` (`main.tex:714-716`, second equivalence): on an accepting state `q ∈ F`
of a transducer `T`, `ω(s, ·)` is piecewise monotone on `I_q` iff `||T||` is piecewise monotone on
`I_q`. -/
theorem isColexPiecewiseMonotoneOn_output_iff_compute {Q : Type w}
    (T : SubsequentialTransducer α β Q) {q : Q} {tq : List β} (htq : T.term q = some tq) :
    IsColexPiecewiseMonotoneOn T.output (T.toPartialDFA.reachSet q) ↔
      IsColexPiecewiseMonotoneOn T.compute (T.toPartialDFA.reachSet q) := by
  rw [← isColexPiecewiseMonotoneOn_append_right_iff tq]
  have hcongr : ∀ w ∈ T.toPartialDFA.reachSet q,
      (T.output w).map (· ++ tq) = T.compute w := by
    intro w hw
    have hev : T.toPartialDFA.eval w = some q := PartialDFA.mem_reachSet.mp hw
    rw [← T.runFrom_start_fst_eq_eval] at hev
    cases hr : T.runFrom T.start w with
    | none => simp [hr] at hev
    | some p =>
      rcases p with ⟨q', out⟩
      simp only [hr, Option.map_some, Option.some.injEq] at hev
      subst hev
      have hout : T.output w = some out := by
        rw [T.output_eq_outFrom, T.outFrom_eq_map_snd, hr]; rfl
      rw [hout, Option.map_some, T.compute_eq_bind, hr]
      simp [htq]
  exact ⟨fun h ↦ h.congr hcongr, fun h ↦ h.congr fun w hw ↦ (hcongr w hw).symm⟩

/-! ### Right-Invariance of `~_f^c` (`lem:right_invariance`, `main.tex:721-743`) -/

private theorem isColexPiecewiseMonotoneOn_image_append_right {f : List α → Option (List β)}
    {S : Set (List α)} (b : List α)
    (hf : IsColexPiecewiseMonotoneOn (fun w ↦ f (w ++ b)) S) :
    IsColexPiecewiseMonotoneOn f ((· ++ b) '' S) := by
  classical
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := isColexPiecewiseMonotoneOn_iff.mp hf
  rw [isColexPiecewiseMonotoneOn_iff]
  refine ⟨(fun C ↦ (· ++ b) '' C) '' P, hPfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hCP, rfl⟩
    have hCconv := isColexConvexIn_iff.mp (hPconv C hCP).1
    have hCmon := isColexMonotoneOn_iff.mp (hPconv C hCP).2
    constructor
    · rw [isColexConvexIn_iff]
      refine ⟨Set.image_mono hCconv.1, ?_⟩
      rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩ _ ⟨z, hzS, rfl⟩ h1 h2
      have hxz : colexLE x z := (colexLE_append_right_iff x z b).mp h1
      have hzy : colexLE z y := (colexLE_append_right_iff z y b).mp h2
      exact ⟨z, hCconv.2 hxC hyC hzS hxz hzy, rfl⟩
    · rw [isColexMonotoneOn_iff]
      rcases hCmon with hinc | hdec
      · left
        rintro _ _ ⟨x, hxC, rfl⟩ ⟨y, hyC, rfl⟩ hxy u v hu hv
        exact hinc hxC hyC ((colexLE_append_right_iff x y b).mp hxy) u v hu hv
      · right
        rintro _ _ ⟨x, hxC, rfl⟩ ⟨y, hyC, rfl⟩ hxy u v hu hv
        exact hdec hxC hyC ((colexLE_append_right_iff x y b).mp hxy) u v hu hv
  · rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨C, hCP, hxC⟩ := hPcov x hxS
    exact ⟨(· ++ b) '' C, ⟨C, hCP, rfl⟩, ⟨x, hxC, rfl⟩⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
    change Disjoint ((· ++ b) '' C₁) ((· ++ b) '' C₂)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy2, heq⟩
    have hxy : y = x := List.append_cancel_right heq
    subst hxy
    exact Set.disjoint_left.mp (hPdisj hC₁ hC₂ hne') hx1 hy2

/-- Lemma `lem:right_invariance` (`main.tex:721-743`): the convex syntactic equivalence `~_f^c` is
right-invariant on `Pref(dom(f))`. -/
theorem convexSyntacticCongr_right_invariant (f : List α → Option (List β))
    {u v : List α} (hv : v ∈ prefSet (partDom f))
    (h : convexSyntacticCongr f u v) (a : α) (hua : u ++ [a] ∈ prefSet (partDom f)) :
    v ++ [a] ∈ prefSet (partDom f) ∧ convexSyntacticCongr f (u ++ [a]) (v ++ [a]) := by
  let P := prefSet (partDom f)
  have huv_syn : syntacticCongr f u v := convexSyntacticCongr_syntactic hv h
  have hva : v ++ [a] ∈ P := (syntacticCongr_mem_prefSet_iff huv_syn [a]).mp hua
  refine ⟨hva, ?_, ?_⟩
  · -- First condition: `[ua, va]± ⊆ [ua]_f`.
    intro w hw
    have hw0 := mem_colexUIcc.mp hw
    rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
      have htP : t ∈ P := prefSet_prefix_closed hw0.1
      have hut : syntacticCongr f u t := h.1 t (mem_colexUIcc.mpr ⟨htP, Or.inl ⟨ht1, ht2⟩⟩)
      exact syntacticCongr_right_invariant hut [a] hua
    · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
      have htP : t ∈ P := prefSet_prefix_closed hw0.1
      have hut : syntacticCongr f u t := h.1 t (mem_colexUIcc.mpr ⟨htP, Or.inr ⟨ht1, ht2⟩⟩)
      exact syntacticCongr_right_invariant hut [a] hua
  · -- Second condition: `f̂` is piecewise monotone on `[ua, va]± = ([u, v]± ∩ {t | ta ∈ P}) · a`.
    let S : Set (List α) := {t ∈ colexUIcc P u v | t ++ [a] ∈ P}
    have himg : colexUIcc P (u ++ [a]) (v ++ [a]) = (· ++ [a]) '' S := by
      ext w
      constructor
      · intro hw
        have hw0 := mem_colexUIcc.mp hw
        rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
          exact ⟨t, ⟨mem_colexUIcc.mpr ⟨prefSet_prefix_closed hw0.1, Or.inl ⟨ht1, ht2⟩⟩, hw0.1⟩,
            rfl⟩
        · obtain ⟨t, rfl, ht1, ht2⟩ := exists_append_right_of_colexLE_between h1 h2
          exact ⟨t, ⟨mem_colexUIcc.mpr ⟨prefSet_prefix_closed hw0.1, Or.inr ⟨ht1, ht2⟩⟩, hw0.1⟩,
            rfl⟩
      · rintro ⟨t, ⟨htI, hta⟩, rfl⟩
        have ht0 := mem_colexUIcc.mp htI
        rw [mem_colexUIcc]
        refine ⟨hta, ?_⟩
        rcases ht0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(colexLE_append_right_iff u t [a]).mpr h1,
            (colexLE_append_right_iff t v [a]).mpr h2⟩
        · exact Or.inr ⟨(colexLE_append_right_iff v t [a]).mpr h1,
            (colexLE_append_right_iff t u [a]).mpr h2⟩
    rw [himg]
    apply isColexPiecewiseMonotoneOn_image_append_right [a]
    let x := leftQuot (fHat f u) (fHat f (u ++ [a]))
    have hpm_S : IsColexPiecewiseMonotoneOn (fun t ↦ some (fHat f t)) S :=
      h.2.subset (fun _ ht ↦ ht.1)
    have hpm_Sx : IsColexPiecewiseMonotoneOn (fun t ↦ some (fHat f t ++ x)) S := by
      simpa using (isColexPiecewiseMonotoneOn_append_right_iff x).mpr hpm_S
    refine hpm_Sx.congr fun t ht ↦ ?_
    have hut : syntacticCongr f u t := h.1 t ht.1
    have hqeq : leftQuot (fHat f t) (fHat f (t ++ [a])) = x :=
      (syntacticCongr_leftQuot_fHat_eq hut [a] hua).symm
    rw [Option.some.injEq, ← hqeq, append_leftQuot (fHat_isPrefix_append ht.2)]

/-! ### Myhill–Nerode Characterization of Wheeler Functions (`main.tex:748-795`) -/

/-- Lemma `lem:Wheeler_versus_finite` (`main.tex:748-765`): if `f` is realized by a Wheeler
transducer, then `~_f^c` has finite index and `f̂` is piecewise monotone on every `~_f^c`-class. -/
theorem IsWheelerFunction.finite_convexSyntacticQuotient_and_piecewiseMonotone
    {f : List α → Option (List β)} (hf : IsWheelerFunction f) :
    Finite (Quotient (convexSyntacticSetoid f)) ∧
      ∀ u ∈ prefSet (partDom f),
        IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) (convexSyntacticClass f u) := by
  classical
  obtain ⟨Q, T, hW, rfl⟩ := isWheelerFunction_iff.mp hf
  obtain ⟨hDFA, hPM⟩ := SubsequentialTransducer.isWheeler_iff.mp hW
  have : Finite Q := (PartialDFA.isWheelerDFA_iff.mp hDFA).1
  let P := prefSet (partDom T.compute)
  have hP_eval : ∀ w ∈ P, ∃ q, T.toPartialDFA.eval w = some q := fun w hw ↦
    T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts (by rwa [← T.partDom_compute_eq_accepts])
  -- Any state reached by a word in `P` has its entire reaching set contained in `P`.
  have hreach_sub_P : ∀ {q : Q} {u : List α}, u ∈ P → T.toPartialDFA.eval u = some q →
      T.toPartialDFA.reachSet q ⊆ P := by
    intro q u hu hqu w hw
    have hw_ev : T.toPartialDFA.eval w = some q := PartialDFA.mem_reachSet.mp hw
    obtain ⟨v, hv⟩ := (@mem_prefSet α (partDom T.compute) u).mp hu
    obtain ⟨y, hy⟩ := mem_partDom.mp hv
    obtain ⟨r, out₁, out₂, hrunuv, htr, _⟩ := T.compute_eq_some_iff.mp hy
    rw [T.runFrom_append] at hrunuv
    cases hru : T.runFrom T.start u with
    | none => simp [hru] at hrunuv
    | some pu =>
      rcases pu with ⟨qu, outu⟩
      have hqu' : qu = q := by
        have h1 : T.toPartialDFA.eval u = some qu := by
          rw [← T.runFrom_start_fst_eq_eval, hru]; rfl
        rw [hqu] at h1
        exact (Option.some.inj h1).symm
      subst hqu'
      simp only [hru, Option.bind_some] at hrunuv
      obtain ⟨⟨r', outv⟩, hrunv, hpair⟩ := Option.map_eq_some_iff.mp hrunuv
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩
      have hrw_ex : ∃ outw, T.runFrom T.start w = some (qu, outw) := by
        have hw' : T.toPartialDFA.eval w = some qu := hw_ev
        rw [← T.runFrom_start_fst_eq_eval] at hw'
        cases hrw : T.runFrom T.start w with
        | none => simp [hrw] at hw'
        | some pw =>
          rcases pw with ⟨qw, outw⟩
          simp only [hrw, Option.map_some, Option.some.injEq] at hw'
          subst hw'
          exact ⟨outw, rfl⟩
      obtain ⟨outw, hrunw⟩ := hrw_ex
      refine (@mem_prefSet α (partDom T.compute) w).mpr
        ⟨v, mem_partDom.mpr ⟨outw ++ outv ++ out₂, T.compute_eq_some_iff.mpr
          ⟨r', outw ++ outv, out₂, ?_, htr, rfl⟩⟩⟩
      simp [T.runFrom_append, hrunw, hrunv]
  -- Key step: `~_T` refines `~_f^c` on `P`.
  have href : ∀ u v : P, T.stateEquiv u.1 v.1 → convexSyntacticCongr T.compute u.1 v.1 := by
    intro u v hse
    obtain ⟨q, hqu⟩ := hP_eval u.1 u.2
    have hqv : T.toPartialDFA.eval v.1 = some q :=
      (SubsequentialTransducer.stateEquiv_iff.mp hse) ▸ hqu
    have hIq_sub : T.toPartialDFA.reachSet q ⊆ P := hreach_sub_P u.2 hqu
    have hIq_conv := isColexConvexIn_iff.mp (hDFA.reachSet_convex q)
    have hI_sub_Iq : colexUIcc P u.1 v.1 ⊆ T.toPartialDFA.reachSet q := by
      intro w hw
      have hw0 := mem_colexUIcc.mp hw
      obtain ⟨qw, hqw⟩ := hP_eval w hw0.1
      have hw_def : (T.toPartialDFA.eval w).isSome := by simp [hqw]
      have hqu' : u.1 ∈ T.toPartialDFA.reachSet q := PartialDFA.mem_reachSet.mpr hqu
      have hqv' : v.1 ∈ T.toPartialDFA.reachSet q := PartialDFA.mem_reachSet.mpr hqv
      rcases hw0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hIq_conv.2 hqu' hqv' hw_def h1 h2
      · exact hIq_conv.2 hqv' hqu' hw_def h1 h2
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · have hwq : T.toPartialDFA.eval w = some q := PartialDFA.mem_reachSet.mp (hI_sub_Iq hw)
      exact stateEquiv_le_syntacticCongr T u.2 (mem_colexUIcc.mp hw).1
        (SubsequentialTransducer.stateEquiv_iff.mpr (hqu.trans hwq.symm))
    · have hfHat_Iq : IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat T.compute w))
          (T.toPartialDFA.reachSet q) :=
        (isColexPiecewiseMonotoneOn_output_iff_fHat T hIq_sub).mp (hPM q)
      exact hfHat_Iq.subset hI_sub_Iq
  -- Part 1: Finite index of `~_f^c` (injects into finite `Q`).
  constructor
  · let g : Quotient (convexSyntacticSetoid T.compute) → Q := fun c ↦
      let u := (Quotient.exists_rep c).choose
      (hP_eval u.1 u.2).choose
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ hEq
      let u₁ := (Quotient.exists_rep c₁).choose
      let u₂ := (Quotient.exists_rep c₂).choose
      have hc₁ : Quotient.mk (convexSyntacticSetoid T.compute) u₁ = c₁ :=
        (Quotient.exists_rep c₁).choose_spec
      have hc₂ : Quotient.mk (convexSyntacticSetoid T.compute) u₂ = c₂ :=
        (Quotient.exists_rep c₂).choose_spec
      have hev₁ : T.toPartialDFA.eval u₁.1 = some (g c₁) := (hP_eval u₁.1 u₁.2).choose_spec
      have hev₂ : T.toPartialDFA.eval u₂.1 = some (g c₂) := (hP_eval u₂.1 u₂.2).choose_spec
      have hse : T.stateEquiv u₁.1 u₂.1 := by
        rw [SubsequentialTransducer.stateEquiv_iff, hev₁, hev₂, hEq]
      rw [← hc₁, ← hc₂]
      exact Quotient.sound (s := convexSyntacticSetoid T.compute) (href u₁ u₂ hse)
    exact Finite.of_injective g hg_inj
  -- Part 2: Each `~_f^c`-class `[u]_f^c` is a finite union of convex sets `I_q`.
  · intro u hu
    let Qu : Set Q := {q | ∃ w ∈ convexSyntacticClass T.compute u, T.toPartialDFA.eval w = some q}
    have hcls_eq : convexSyntacticClass T.compute u = ⋃ q ∈ Qu, T.toPartialDFA.reachSet q := by
      ext w
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hw
        obtain ⟨q, hqw⟩ := hP_eval w hw.1
        exact ⟨q, ⟨w, hw, hqw⟩, PartialDFA.mem_reachSet.mpr hqw⟩
      · rintro ⟨q, ⟨w₀, hw₀, hqw₀⟩, hqw⟩
        have hwP : w ∈ P := hreach_sub_P hw₀.1 hqw₀ hqw
        have hse : T.stateEquiv w₀ w := by
          rw [SubsequentialTransducer.stateEquiv_iff, hqw₀, PartialDFA.mem_reachSet.mp hqw]
        have hrel : convexSyntacticCongr T.compute w₀ w := href ⟨w₀, hw₀.1⟩ ⟨w, hwP⟩ hse
        exact ⟨hwP, (convexSyntacticCongr_equivalence T.compute).trans
          (x := ⟨u, hu⟩) (y := ⟨w₀, hw₀.1⟩) (z := ⟨w, hwP⟩) hw₀.2 hrel⟩
    rw [hcls_eq]
    refine IsColexPiecewiseMonotoneOn.biUnion_convex (S := P) (Set.toFinite Qu) ?_ ?_
    · intro q hq
      obtain ⟨w₀, hw₀, hqw₀⟩ := hq
      have hIq_sub : T.toPartialDFA.reachSet q ⊆ P := hreach_sub_P hw₀.1 hqw₀
      have hIq_conv := isColexConvexIn_iff.mp (hDFA.reachSet_convex q)
      rw [isColexConvexIn_iff]
      refine ⟨hIq_sub, fun x hx y hy z hz h1 h2 ↦ ?_⟩
      obtain ⟨qz, hqz⟩ := hP_eval z hz
      exact hIq_conv.2 hx hy (by simp [hqz]) h1 h2
    · intro q hq
      obtain ⟨w₀, hw₀, hqw₀⟩ := hq
      have hIq_sub : T.toPartialDFA.reachSet q ⊆ P := hreach_sub_P hw₀.1 hqw₀
      exact (isColexPiecewiseMonotoneOn_output_iff_fHat T hIq_sub).mp (hPM q)

/-- Refinement `~'` of `~_f^c` isolating the empty word `ε` in a singleton class
(`main.tex:771-773`). -/
private def isoEmptyRel {f : List α → Option (List β)}
    (u v : prefSet (partDom f)) : Prop :=
  (u.1 = [] ∧ v.1 = []) ∨ (u.1 ≠ [] ∧ v.1 ≠ [] ∧ convexSyntacticCongr f u.1 v.1)

private def isoEmptySetoid (f : List α → Option (List β)) : Setoid (prefSet (partDom f)) where
  r := isoEmptyRel
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      by_cases h : u.1 = []
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨h, h, (convexSyntacticCongr_equivalence f).refl u⟩
    · rintro u v (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1, (convexSyntacticCongr_equivalence f).symm h3⟩
    · rintro u v w (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) (⟨h4, h5⟩ | ⟨h4, h5, h6⟩)
      · exact Or.inl ⟨h1, h5⟩
      · exact (h4 h2).elim
      · exact (h2 h4).elim
      · exact Or.inr ⟨h1, h5, (convexSyntacticCongr_equivalence f).trans h3 h6⟩

/-- Lemma `lem:finite_versus_Wheeler` (`main.tex:768-790`): if `~_f^c` has finite index and `f̂`
is piecewise monotone on every `~_f^c`-class, then `f` is a Wheeler function. -/
theorem isWheelerFunction_of_finite_convexSyntacticQuotient
    {f : List α → Option (List β)}
    (hfin : Finite (Quotient (convexSyntacticSetoid f)))
    (hpm : ∀ u ∈ prefSet (partDom f),
      IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) (convexSyntacticClass f u)) :
    IsWheelerFunction f := by
  classical
  by_cases hne : (partDom f).Nonempty
  · let Tf := choffrutTransducer f
    have hTf_comp : Tf.compute = f := choffrutTransducer_compute f
    have hne' : (partDom Tf.compute).Nonempty := by rwa [hTf_comp]
    let P := prefSet (partDom Tf.compute)
    have hP_eq : P = prefSet (partDom f) := by dsimp only [P]; rw [hTf_comp]
    have hmemP : ∀ {w}, w ∈ P → w ∈ prefSet (partDom f) := fun h ↦ by rwa [← hP_eq]
    -- Transport `isoEmptySetoid f` along `hP_eq`.
    let S : Setoid P :=
      { r := fun u v ↦ (u.1 = [] ∧ v.1 = []) ∨
          (u.1 ≠ [] ∧ v.1 ≠ [] ∧ convexSyntacticCongr f u.1 v.1)
        iseqv := by
          refine ⟨?_, ?_, ?_⟩
          · intro u
            by_cases h : u.1 = []
            · exact Or.inl ⟨h, h⟩
            · exact Or.inr ⟨h, h, (convexSyntacticCongr_equivalence f).refl ⟨u.1, hmemP u.2⟩⟩
          · rintro u v (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
            · exact Or.inl ⟨h2, h1⟩
            · exact Or.inr ⟨h2, h1, (convexSyntacticCongr_equivalence f).symm
                (x := ⟨u.1, hmemP u.2⟩) (y := ⟨v.1, hmemP v.2⟩) h3⟩
          · rintro u v w (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) (⟨h4, h5⟩ | ⟨h4, h5, h6⟩)
            · exact Or.inl ⟨h1, h5⟩
            · exact (h4 h2).elim
            · exact (h2 h4).elim
            · exact Or.inr ⟨h1, h5, (convexSyntacticCongr_equivalence f).trans
                (x := ⟨u.1, hmemP u.2⟩) (y := ⟨v.1, hmemP v.2⟩) (z := ⟨w.1, hmemP w.2⟩)
                h3 h6⟩ }
    -- Finite index of `S`: injects into `Option (Quotient (convexSyntacticSetoid f))`.
    have hSfin : Finite (Quotient S) := by
      let enc : Quotient S → Option (Quotient (convexSyntacticSetoid f)) :=
        Quotient.lift
          (fun u : P ↦ if u.1 = [] then none else
            some (Quotient.mk (convexSyntacticSetoid f) ⟨u.1, hmemP u.2⟩))
          (fun u v huv ↦ by
            rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · simp [h1, h2]
            · simp only [h1, h2, ite_false, Option.some.injEq]
              exact Quotient.sound (s := convexSyntacticSetoid f) h3)
      have henc_inj : Function.Injective enc := by
        intro c₁ c₂ hEq
        obtain ⟨u₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨u₂, rfl⟩ := Quotient.exists_rep c₂
        change (if u₁.1 = [] then none else some _) = (if u₂.1 = [] then none else some _) at hEq
        by_cases h1 : u₁.1 = [] <;> by_cases h2 : u₂.1 = []
        · exact Quotient.sound (s := S) (Or.inl ⟨h1, h2⟩)
        · simp [h1, h2] at hEq
        · simp [h1, h2] at hEq
        · simp only [h1, h2, ite_false, Option.some.injEq] at hEq
          exact Quotient.sound (s := S)
            (Or.inr ⟨h1, h2, Quotient.exact (s := convexSyntacticSetoid f) hEq⟩)
      exact Finite.of_injective enc henc_inj
    -- Right-invariance of `S`.
    have hRI : ∀ (u v : P) (a : α) (hu : u.1 ++ [a] ∈ P) (hv : v.1 ++ [a] ∈ P),
        S.r u v → S.r ⟨u.1 ++ [a], hu⟩ ⟨v.1 ++ [a], hv⟩ := by
      intro u v a hu hv huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · right
        dsimp only
        have hne_a : [a] ≠ [] := List.cons_ne_nil a []
        have haP : [a] ∈ prefSet (partDom f) := by
          have h' : u.1 ++ [a] ∈ prefSet (partDom f) := hmemP hu
          rwa [h1, List.nil_append] at h'
        rw [h1, h2, List.nil_append]
        exact ⟨hne_a, hne_a, (convexSyntacticCongr_equivalence f).refl ⟨[a], haP⟩⟩
      · right
        have hne1 : u.1 ++ [a] ≠ [] := by simp
        have hne2 : v.1 ++ [a] ≠ [] := by simp
        exact ⟨hne1, hne2,
          (convexSyntacticCongr_right_invariant f (hmemP v.2) h3 a (hmemP hu)).2⟩
    -- Refinement `S ≤ ~_{T_f}`.
    have hRef : ∀ u v : P, S.r u v → Tf.stateEquiv u.1 v.1 := by
      intro u v huv
      rw [SubsequentialTransducer.stateEquiv_iff]
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [h1, h2]
      · rw [← Tf.runFrom_start_fst_eq_eval, ← Tf.runFrom_start_fst_eq_eval]
        dsimp only [Tf]
        rw [choffrutTransducer_start, choffrutTransducer_runFrom_start f h1,
          choffrutTransducer_runFrom_start f h2]
        have hu' : u.1 ∈ prefSet (partDom f) := hmemP u.2
        have hv' : v.1 ∈ prefSet (partDom f) := hmemP v.2
        simp only [hu', hv', ↓reduceDIte, Option.map_some, Option.some.injEq]
        exact Quotient.sound (s := syntacticCongrSetoid f)
          (syntacticCongrSetoid_r.mpr (convexSyntacticCongr_syntactic hv' h3))
    -- Convexity of `S`-classes in `P`.
    have hConv : ∀ (u v z : P), S.r u v → colexLE u.1 z.1 → colexLE z.1 v.1 → S.r u z := by
      intro u v z huv huz hzv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left
        rw [h1] at huz; rw [h2] at hzv
        exact ⟨h1, colexLE_antisymm hzv (colexLE_nil z.1)⟩
      · right
        have hzne : z.1 ≠ [] := by
          intro hz0
          rw [hz0] at huz
          exact h1 (colexLE_antisymm huz (colexLE_nil u.1))
        have hcls := isColexConvexIn_iff.mp (convexSyntacticClass_convex f (hmemP u.2))
        have hu_in : u.1 ∈ convexSyntacticClass f u.1 :=
          ⟨hmemP u.2, (convexSyntacticCongr_equivalence f).refl ⟨u.1, hmemP u.2⟩⟩
        have hv_in : v.1 ∈ convexSyntacticClass f u.1 := ⟨hmemP v.2, h3⟩
        have hz_in : z.1 ∈ convexSyntacticClass f u.1 :=
          hcls.2 hu_in hv_in (hmemP z.2) huz hzv
        exact ⟨h1, hzne, hz_in.2⟩
    -- Build `T_q = (T_f)_{~'}` and verify it is a Wheeler transducer computing `f`.
    let Tq := quotientTransducer Tf hne' S hRI hRef
    have hTq_dfa : Tq.toPartialDFA.IsWheelerDFA :=
      quotientTransducer_isWheelerDFA_of_convex Tf hne' S hRI hRef hConv
    have hTq_pm : ∀ c : Quotient S,
        IsColexPiecewiseMonotoneOn Tq.output (Tq.toPartialDFA.reachSet c) := by
      intro c
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      by_cases hu0 : u.1 = []
      · have hsing : Tq.toPartialDFA.reachSet (Quotient.mk S u) = {[]} := by
          ext w
          rw [PartialDFA.mem_reachSet, quotientTransducer_eval, Set.mem_singleton_iff]
          by_cases hw : w ∈ P
          · rw [dite_eq_left_of_eq_true (eq_true hw)]
            simp only [Option.some.injEq]
            constructor
            · intro hq
              rcases Quotient.exact (s := S) hq with ⟨hw0, _⟩ | ⟨_, hu', _⟩
              · exact hw0
              · exact (hu' hu0).elim
            · rintro rfl
              exact Quotient.sound (s := S) (Or.inl ⟨rfl, hu0⟩)
          · rw [dite_eq_right_of_eq_false (eq_false hw)]
            simp only [reduceCtorEq, false_iff]
            rintro rfl
            exact hw (nil_mem_prefSet_iff.mpr hne')
        rw [hsing]
        exact isColexPiecewiseMonotoneOn_singleton _ []
      · have hreach_sub : Tq.toPartialDFA.reachSet (Quotient.mk S u) ⊆
            convexSyntacticClass f u.1 := by
          intro w hw
          rw [PartialDFA.mem_reachSet, quotientTransducer_eval] at hw
          by_cases hwp : w ∈ P
          · rw [dite_eq_left_of_eq_true (eq_true hwp)] at hw
            rcases Quotient.exact (s := S) (Option.some.inj hw) with ⟨_, hu'⟩ | ⟨_, _, hrel⟩
            · exact (hu0 hu').elim
            · exact ⟨hmemP hwp, (convexSyntacticCongr_equivalence f).symm
                (x := ⟨w, hmemP hwp⟩) (y := ⟨u.1, hmemP u.2⟩) hrel⟩
          · rw [dite_eq_right_of_eq_false (eq_false hwp)] at hw
            cases hw
        have hpm_sub := (hpm u.1 (hmemP u.2)).subset hreach_sub
        refine hpm_sub.congr fun w hw ↦ ?_
        have hwp : w ∈ P := by
          rw [hP_eq]; exact (hreach_sub hw).1
        have hwne : w ≠ [] := by
          rw [PartialDFA.mem_reachSet, quotientTransducer_eval,
            dite_eq_left_of_eq_true (eq_true hwp)] at hw
          rcases Quotient.exact (s := S) (Option.some.inj hw) with ⟨_, hu'⟩ | ⟨hw', _, _⟩
          · exact (hu0 hu').elim
          · exact hw'
        rw [quotientTransducer_output Tf hne' S hRI hRef hwp,
          Tf.output_eq_outFrom, Tf.outFrom_eq_map_snd]
        dsimp only [Tf]
        rw [choffrutTransducer_start, choffrutTransducer_runFrom_start f hwne,
          dite_eq_left_of_eq_true (eq_true (hmemP hwp))]
        rfl
    have hTq_wheeler : Tq.IsWheeler := SubsequentialTransducer.isWheeler_iff.mpr ⟨hTq_dfa, hTq_pm⟩
    have hTq_comp : Tq.compute = f := by
      rw [quotientTransducer_compute Tf hne' S hRI hRef, hTf_comp]
    rw [← hTq_comp]
    exact isWheelerFunction_of_transducer hTq_wheeler
  · have hnone : f = fun _ ↦ none := by
      funext w
      cases h : f w with
      | none => rfl
      | some y => exact (hne ⟨w, mem_partDom.mpr ⟨y, h⟩⟩).elim
    rw [hnone]
    exact isWheelerFunction_none

/-- Theorem `thm:subseq_wheeler_finite_index` (`main.tex:794-795`): a partial function
`f : α* ⇀ β*` is computed by a Wheeler transducer if and only if `~_f^c` has finite index and `f̂`
is piecewise monotone over each `~_f^c`-class. -/
theorem isWheelerFunction_iff_convexSyntacticCongr (f : List α → Option (List β)) :
    IsWheelerFunction f ↔
      Finite (Quotient (convexSyntacticSetoid f)) ∧
        ∀ u ∈ prefSet (partDom f),
          IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) (convexSyntacticClass f u) :=
  ⟨IsWheelerFunction.finite_convexSyntacticQuotient_and_piecewiseMonotone,
    fun ⟨hfin, hpm⟩ ↦ isWheelerFunction_of_finite_convexSyntacticQuotient hfin hpm⟩

/-! ### Transducer-Free Characterization (`transducerFree`, `main.tex:800-829`) -/

/-- Helper (`main.tex:822`, `827`): if `f` is piecewise monotone on `dom(f)` and `S ⊆ [u]_f`
(inside `Pref(dom(f))`), then `f̂` is piecewise monotone on `S`. -/
private theorem fHat_piecewiseMonotoneOn_of_subset_syntacticClass
    {f : List α → Option (List β)} (hpm : IsColexPiecewiseMonotone f)
    {u : List α} (hu : u ∈ prefSet (partDom f)) {S : Set (List α)}
    (hS : ∀ w ∈ S, syntacticCongr f u w) :
    IsColexPiecewiseMonotoneOn (fun w ↦ some (fHat f w)) S := by
  obtain ⟨b, hb⟩ := (@mem_prefSet α (partDom f) u).mp hu
  obtain ⟨yu, hyu⟩ := mem_partDom.mp hb
  let x := leftQuot (fHat f u) yu
  have himg_sub : (· ++ b) '' S ⊆ partDom f := by
    rintro _ ⟨w, hwS, rfl⟩
    exact (syntacticCongr_dom_iff (hS w hwS) b).mp hb
  have hpm_img : IsColexPiecewiseMonotoneOn f ((· ++ b) '' S) :=
    (isColexPiecewiseMonotone_iff.mp hpm).subset himg_sub
  have hpm_comp : IsColexPiecewiseMonotoneOn (fun w ↦ f (w ++ b)) S :=
    isColexPiecewiseMonotoneOn_comp_append_right b hpm_img
  have hcongr : ∀ w ∈ S, f (w ++ b) = some (fHat f w ++ x) := by
    intro w hwS
    obtain ⟨x', hxu, hxw⟩ := syntacticCongr_exists_suffix (hS w hwS) hb
    rw [hyu] at hxu
    have hx' : x' = x := (leftQuot_eq_of_append_eq (Option.some.inj hxu).symm).symm
    rwa [hx'] at hxw
  have hpm_append : IsColexPiecewiseMonotoneOn (fun w ↦ (some (fHat f w)).map (· ++ x)) S :=
    hpm_comp.congr hcongr
  exact (isColexPiecewiseMonotoneOn_append_right_iff x).mp hpm_append

/-- Theorem `transducerFree` (`main.tex:800-829`): a subsequential function `f : α* ⇀ β*` is a
Wheeler function if and only if every co-lexicographically monotone sequence in `Pref(dom(f))`
eventually lies in a single `~_f`-class and `f` is piecewise monotone. -/
theorem isWheelerFunction_iff_monotone_eventually_syntactic_and_piecewiseMonotone
    {f : List α → Option (List β)} (hsub : IsSubsequential f) :
    IsWheelerFunction f ↔
      (∀ s : ℕ → List α, (∀ n, s n ∈ prefSet (partDom f)) → IsColexMonotoneSeq s →
        ∃ N, ∀ i ≥ N, ∀ j ≥ N, syntacticCongr f (s i) (s j)) ∧
      IsColexPiecewiseMonotone f := by
  classical
  constructor
  · -- (`⟹`) `main.tex:805-812`
    intro hW
    obtain ⟨Q, T, hWT, rfl⟩ := isWheelerFunction_iff.mp hW
    obtain ⟨hDFA, hPM⟩ := SubsequentialTransducer.isWheeler_iff.mp hWT
    have : Finite Q := (PartialDFA.isWheelerDFA_iff.mp hDFA).1
    constructor
    · intro s hsP hmono
      have hdef : ∀ n, (T.toPartialDFA.eval (s n)).isSome := fun n ↦ by
        obtain ⟨q, hq⟩ := T.toPartialDFA.eval_isSome_of_mem_prefSet_accepts
          (by rw [← T.partDom_compute_eq_accepts]; exact hsP n)
        simp [hq]
      obtain ⟨N, q, hN⟩ := hDFA.eventually_const_eval hdef hmono
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      exact stateEquiv_le_syntacticCongr T (hsP i) (hsP j)
        (SubsequentialTransducer.stateEquiv_iff.mpr ((hN i hi).trans (hN j hj).symm))
    · rw [isColexPiecewiseMonotone_iff]
      let F := T.toPartialDFA.accept
      have hdom_eq : partDom T.compute = ⋃ q ∈ F, T.toPartialDFA.reachSet q := by
        ext w
        rw [T.partDom_compute_eq_accepts]
        change w ∈ T.toPartialDFA.accepts ↔ w ∈ ⋃ q ∈ F, T.toPartialDFA.reachSet q
        rw [PartialDFA.mem_accepts]
        simp [F, PartialDFA.mem_reachSet]
      rw [hdom_eq]
      refine IsColexPiecewiseMonotoneOn.biUnion_convex
        (S := {w | (T.toPartialDFA.eval w).isSome}) (Set.toFinite F) ?_ ?_
      · intro q _
        exact hDFA.reachSet_convex q
      · intro q hq
        have hterm : (T.term q).isSome := (T.mem_toPartialDFA_accept q).mp hq
        obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.mp hterm
        exact (isColexPiecewiseMonotoneOn_output_iff_compute T htq).mp (hPM q)
  · -- (`⟸`) `main.tex:815-828`
    rintro ⟨hmono, hpm⟩
    rw [isWheelerFunction_iff_convexSyntacticCongr]
    have hsyn_fin : Finite (Quotient (syntacticCongrSetoid f)) :=
      (isSubsequential_iff_finite_syntacticQuotient f).mp hsub
    refine ⟨?_, ?_⟩
    · -- Show `~_f^c` has finite index by contradiction (`main.tex:815-825`).
      by_contra hinf
      have : Infinite (Quotient (convexSyntacticSetoid f)) := not_finite_iff_infinite.mp hinf
      let proj : Quotient (convexSyntacticSetoid f) → Quotient (syntacticCongrSetoid f) :=
        Quotient.lift (fun u ↦ Quotient.mk (syntacticCongrSetoid f) u) fun u v huv ↦
          Quotient.sound (s := syntacticCongrSetoid f)
            (syntacticCongrSetoid_r.mpr (convexSyntacticCongr_syntactic v.2 huv))
      obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber proj
      have : Infinite {c : Quotient (convexSyntacticSetoid f) // proj c = y} := hy_inf
      let gEmb := Infinite.natEmbedding {c : Quotient (convexSyntacticSetoid f) // proj c = y}
      let g : ℕ → {c : Quotient (convexSyntacticSetoid f) // proj c = y} := gEmb
      have hg_inj : Function.Injective g := gEmb.injective
      let rep : ℕ → prefSet (partDom f) := fun n ↦ (Quotient.exists_rep (g n).1).choose
      have hrep_eq : ∀ n, Quotient.mk (convexSyntacticSetoid f) (rep n) = (g n).1 :=
        fun n ↦ (Quotient.exists_rep (g n).1).choose_spec
      have hrep_inj : Function.Injective (fun n ↦ ColexWord.mk (rep n).1) := by
        intro i j hij
        have hval : rep i = rep j := Subtype.ext (ColexWord.mk.inj hij)
        apply hg_inj
        apply Subtype.ext
        rw [← hrep_eq i, ← hrep_eq j, hval]
      have hrep_syn : ∀ i j, syntacticCongr f (rep i).1 (rep j).1 := by
        intro i j
        have hi : proj (g i).1 = y := (g i).2
        have hj : proj (g j).1 = y := (g j).2
        have hpi : proj (g i).1 = Quotient.mk (syntacticCongrSetoid f) (rep i) := by
          rw [← hrep_eq i]; rfl
        have hpj : proj (g j).1 = Quotient.mk (syntacticCongrSetoid f) (rep j) := by
          rw [← hrep_eq j]; rfl
        rw [hi] at hpi; rw [hj] at hpj
        exact syntacticCongrSetoid_r.mp
          (Quotient.exact (s := syntacticCongrSetoid f) (hpi.symm.trans hpj))
      have hrep_not_conv : ∀ i j, i ≠ j → ¬ convexSyntacticCongr f (rep i).1 (rep j).1 := by
        intro i j hij hrel
        apply hij
        apply hg_inj
        apply Subtype.ext
        rw [← hrep_eq i, ← hrep_eq j]
        exact Quotient.sound (s := convexSyntacticSetoid f) hrel
      obtain ⟨φ, hφ_strict, hsubseq⟩ := exists_strictMono_or_strictAnti_subseq hrep_inj
      -- For every `i`, the interval `[rep (φ i), rep (φ (i+1))]±` cannot be inside `[rep (φ i)]_f`,
      -- because otherwise `f̂` would be piecewise monotone on it (contradicting `¬ ~_f^c`).
      have hwitness : ∀ i : ℕ, ∃ b ∈ prefSet (partDom f),
          (colexLT (rep (φ i)).1 b ∧ colexLT b (rep (φ (i + 1))).1 ∨
           colexLT (rep (φ (i + 1))).1 b ∧ colexLT b (rep (φ i)).1) ∧
          ¬ syntacticCongr f (rep (φ i)).1 b := by
        intro i
        have hne : φ i ≠ φ (i + 1) := (hφ_strict (Nat.lt_succ_self i)).ne
        have hnc := hrep_not_conv (φ i) (φ (i + 1)) hne
        have hnot_sub : ¬ ∀ w ∈ colexUIcc (prefSet (partDom f)) (rep (φ i)).1 (rep (φ (i + 1))).1,
            syntacticCongr f (rep (φ i)).1 w := by
          intro hall
          exact hnc ⟨hall, fHat_piecewiseMonotoneOn_of_subset_syntacticClass hpm (rep (φ i)).2 hall⟩
        push Not at hnot_sub
        obtain ⟨b, hbI, hbnot⟩ := hnot_sub
        have hbI' := mem_colexUIcc.mp hbI
        have hneq1 : b ≠ (rep (φ i)).1 := fun h ↦ hbnot (h ▸ syntacticCongr_refl f _)
        have hneq2 : b ≠ (rep (φ (i + 1))).1 :=
          fun h ↦ hbnot (h ▸ hrep_syn (φ i) (φ (i + 1)))
        refine ⟨b, hbI'.1, ?_, hbnot⟩
        rcases hbI'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨(colexLE_iff_lt_or_eq.mp h1).resolve_right (Ne.symm hneq1),
            (colexLE_iff_lt_or_eq.mp h2).resolve_right hneq2⟩
        · right
          exact ⟨(colexLE_iff_lt_or_eq.mp h1).resolve_right (Ne.symm hneq2),
            (colexLE_iff_lt_or_eq.mp h2).resolve_right hneq1⟩
      choose b hbP hbbet hbnot using hwitness
      let seq : ℕ → List α := fun n ↦ if n % 2 = 0 then (rep (φ (n / 2))).1 else b (n / 2)
      have hseqP : ∀ n, seq n ∈ prefSet (partDom f) := by
        intro n
        dsimp only [seq]
        split_ifs
        · exact (rep (φ (n / 2))).2
        · exact hbP (n / 2)
      have hseq_mono : IsColexMonotoneSeq seq := by
        rw [isColexMonotoneSeq_iff]
        rcases hsubseq with hinc | hdec
        · left
          have hstep : ∀ n, colexLT (seq n) (seq (n + 1)) := by
            intro n
            have hlt_pair : colexLT (rep (φ (n / 2))).1 (rep (φ (n / 2 + 1))).1 :=
              colexWord_lt_iff.mp (hinc (Nat.lt_succ_self (n / 2)))
            have hbet_pos : colexLT (rep (φ (n / 2))).1 (b (n / 2)) ∧
                colexLT (b (n / 2)) (rep (φ (n / 2 + 1))).1 := by
              rcases hbbet (n / 2) with h | ⟨h1, h2⟩
              · exact h
              · exact (colexLT_asymm hlt_pair (colexLT_trans h1 h2)).elim
            by_cases hpar : n % 2 = 0
            · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
              have hdiv : (n + 1) / 2 = n / 2 := by omega
              simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
              exact hbet_pos.1
            · have hpar1 : (n + 1) % 2 = 0 := by omega
              have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
              simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
              exact hbet_pos.2
          have hsm : StrictMono (fun n ↦ ColexWord.mk (seq n)) :=
            strictMono_nat_of_lt_succ fun n ↦ colexWord_lt_iff.mpr (hstep n)
          intro i j hij
          exact colexWord_le_iff.mp (hsm.monotone hij)
        · right
          have hstep : ∀ n, colexLT (seq (n + 1)) (seq n) := by
            intro n
            have hlt_pair : colexLT (rep (φ (n / 2 + 1))).1 (rep (φ (n / 2))).1 :=
              colexWord_lt_iff.mp (hdec (Nat.lt_succ_self (n / 2)))
            have hbet_neg : colexLT (rep (φ (n / 2 + 1))).1 (b (n / 2)) ∧
                colexLT (b (n / 2)) (rep (φ (n / 2))).1 := by
              rcases hbbet (n / 2) with ⟨h1, h2⟩ | h
              · exact (colexLT_asymm hlt_pair (colexLT_trans h1 h2)).elim
              · exact h
            by_cases hpar : n % 2 = 0
            · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
              have hdiv : (n + 1) / 2 = n / 2 := by omega
              simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
              exact hbet_neg.2
            · have hpar1 : (n + 1) % 2 = 0 := by omega
              have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
              simp only [seq, hpar, hpar1, hdiv, ite_true, ite_false]
              exact hbet_neg.1
          have hsa : StrictAnti (fun n ↦ ColexWord.mk (seq n)) :=
            strictAnti_nat_of_succ_lt fun n ↦ colexWord_lt_iff.mpr (hstep n)
          intro i j hij
          exact colexWord_le_iff.mp (hsa.antitone hij)
      obtain ⟨N, hN⟩ := hmono seq hseqP hseq_mono
      have h1 := hN (2 * N) (by omega) (2 * N + 1) (by omega)
      have hmod1 : (2 * N) % 2 = 0 := by omega
      have hmod2 : (2 * N + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * N) / 2 = N := by omega
      have hdiv2 : (2 * N + 1) / 2 = N := by omega
      simp only [seq, hmod1, hmod2, hdiv1, hdiv2, ite_true, ite_false] at h1
      exact hbnot N h1
    · -- Show `f̂` is piecewise monotone on every `~_f^c`-class (`main.tex:826-828`).
      intro u hu
      exact fHat_piecewiseMonotoneOn_of_subset_syntacticClass hpm hu
        fun w hw ↦ convexSyntacticCongr_syntactic hw.1 hw.2

end ConvexSyntactic

end Papers.arxiv_2606_29405
