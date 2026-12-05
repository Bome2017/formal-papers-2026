module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_31880.MetricLogics
public import Papers.arxiv_2606_31880.Quasiparks

import Papers.arxiv_2606_31880.FMP
import Papers.arxiv_2606_31880.TopConnectedSpace

/-!
# Metric and Metric-Topological Completeness of Logics of Connectedness (`arXiv:2606.31880`)

Main completeness theorems, suitable-frame characterization, positive-singleton rescaling, and
separation/consistency witnesses from John Harding and Ilya Shapirovsky,
*On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`):

1. **Completeness for graph-connected ($a$-connected) metric spaces**: for any set `A` of positive
   real numbers and `a : A`, both the logic of all $a$-connected metric spaces and the logic of all
   finite $a$-connected metric spaces equal $\mathrm{Metr}(A) + \mathrm{Con}_a$
   (`finite_aConnected_metric_completeness`, `aConnected_metric_completeness`, `thm_r_conn_compl`),
   yielding the finite model property for arbitrary positive parameter alphabets
   (`fmp_metrLogic_add_con_infinite`).
2. **Suitable frames and Kripke completeness of $\mathrm{S4UC}_{<1}$**: Kripke frames
   `s4uc1Frame W S`, suitable quasipark frames `IsSuitableFrame W S`, connectedness of quasiparks
   (`IsQuasipark.frameConnected`), relational frame characterization
   (`s4uc1Frame_conditions_of_validSetOnFrame`, `validSetOnFrame_s4uc1Logic_of_conditions`,
   `validSetOnFrame_s4uc1Logic_iff`), monotonicity properties (`s4uc1Frame_props`), and completeness
   with respect to suitable frames (`s4uc1_suitable_completeness`).
3. **Completeness for connected and connected compact metric spaces**: in the language with the
   topological closure modality, universal modality, and a single distance modality, both the logic
   of all connected metric spaces and the logic of all connected compact metric spaces equal
   $\mathrm{S4UC}_{<1}$ (`s4uc1_connected_compact_metric_completeness`,
   `s4uc1_connected_metric_completeness`, `thm_top_conn_compl`), together with the positive
   singleton rescaling equivalence (`rescaleADiaMod`,
   `mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic`,
   `s4uc1_connected_compact_metric_completeness_pos`,
   `s4uc1_connected_metric_completeness_pos`).
4. **Separation and consistency**: concrete metric-space countermodels and models establishing
   strictness of the connectedness extensions and consistency/nontriviality of the logics
   (`aCon_not_mem_metrLogic`, `metrLogic_ssubset_metrLogic_add_con`,
   `consistent_metrLogic_add_con`, `conTop_not_mem_metrDiaLogic`,
   `metrDiaLogic_ssubset_s4uc1Logic`, `consistent_s4uc1Logic`,
   `dia_dist_imp_not_mem_s4uc1Logic`).

## Main declarations

- `finite_aConnected_metric_completeness`, `aConnected_metric_completeness`, `thm_r_conn_compl`,
  `fmp_metrLogic_add_con_infinite`.
- `s4uc1Frame`, `IsSuitableFrame`, `IsQuasipark.frameConnected`,
  `s4uc1Frame_conditions_of_validSetOnFrame`, `validSetOnFrame_s4uc1Logic_of_conditions`,
  `validSetOnFrame_s4uc1Logic_iff`, `s4uc1Frame_props`, `s4uc1_suitable_completeness`.
- `s4uc1_connected_compact_metric_completeness`, `s4uc1_connected_metric_completeness`,
  `thm_top_conn_compl`, `rescaleADiaMod`, `mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic`,
  `s4uc1_connected_compact_metric_completeness_pos`, `s4uc1_connected_metric_completeness_pos`.
- `aCon_not_mem_metrLogic`, `metrLogic_ssubset_metrLogic_add_con`, `consistent_metrLogic_add_con`,
  `conTop_not_mem_metrDiaLogic`, `metrDiaLogic_ssubset_s4uc1Logic`, `consistent_s4uc1Logic`,
  `dia_dist_imp_not_mem_s4uc1Logic`.

## Source correspondence

- `sections/4-5-MetrComp.tex`:
  - `\label{sec:a-conn}`, `\label{thm:r-conn-compl}` (lines 6–67):
    `finite_aConnected_metric_completeness`, `aConnected_metric_completeness`, `thm_r_conn_compl`,
    `fmp_metrLogic_add_con_infinite`.
  - `\label{sec:top-conn}` (lines 111–134): `rescaleADiaMod`,
    `mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic`,
    `s4uc1_connected_compact_metric_completeness_pos`,
    `s4uc1_connected_metric_completeness_pos`.
  - `\label{sub:quasi}`, `\label{cor:suitable}` (lines 148–235):
    `s4uc1Frame`, `IsSuitableFrame`, `IsQuasipark.frameConnected`,
    `s4uc1Frame_conditions_of_validSetOnFrame`, `validSetOnFrame_s4uc1Logic_of_conditions`,
    `validSetOnFrame_s4uc1Logic_iff`, `s4uc1Frame_props`, `s4uc1_suitable_completeness`.
  - Main connected-metric completeness theorem (lines 668–674):
    `s4uc1_connected_compact_metric_completeness`, `s4uc1_connected_metric_completeness`,
    `thm_top_conn_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

/-! ### Completeness for Graph-Connected Metric Spaces -/

section GraphConnectedCompleteness

private lemma not_mem_neg_neg_of_not_mem {ι P : Type*} {Ax : Set (PolyFormula ι P)}
    {φ : PolyFormula ι P} (h : φ ∉ NormalLogicGen Ax) : φ.neg.neg ∉ NormalLogicGen Ax := fun hnn ↦
  h <| mem_normalLogicGen_iff.mpr <| Derives.mp (Derives.taut fun v hbot himp ↦ by
    simp only [PolyFormula.neg_def, himp, hbot]; cases v φ <;> rfl) (mem_normalLogicGen_iff.mp hnn)

private lemma logicAdd_normalLogicGen_eq {ι P : Type*} (Ax : Set (PolyFormula ι P))
    (ψ : PolyFormula ι P) : logicAdd (NormalLogicGen Ax) ψ = NormalLogicGen (Ax ∪ {ψ}) := by
  rw [logicAdd_def]
  refine Set.Subset.antisymm (normalLogicGen_minimal (isNormalLogic_normalLogicGen _) ?_)
    (normalLogicGen_mono (Set.union_subset_union_left _ (subset_normalLogicGen Ax)))
  rintro χ (hχ | hχ)
  · exact normalLogicGen_mono Set.subset_union_left hχ
  · exact subset_normalLogicGen _ (Set.mem_union_right _ hχ)

private lemma relListAux_iff_relList {ι W : Type*} (R : ι → W → W → Prop)
    (l : List ι) (x y : W) : RelListAux R l x y ↔ relList R l x y := by
  induction l generalizing x with
  | nil => simp
  | cons r l ih => simp only [relListAux_cons, relList_cons, relComp_iff, ih]

private def embAMod {B A : Set ℝ} (hBA : B ⊆ A) : AMod B → AMod A
  | .univ => .univ | .dist r => .dist ⟨r.val, hBA r.property⟩

private noncomputable def retractAMod {B A : Set ℝ} (b₀ : B) : AMod A → AMod B
  | .univ => .univ
  | .dist r => @dite _ (r.val ∈ B) (Classical.propDecidable _) (fun hr ↦ .dist ⟨r.val, hr⟩)
      fun _ ↦ .dist b₀

private lemma mapMod_embAMod_retractAMod {B A : Set ℝ} (hBA : B ⊆ A) (b₀ : B)
    {φ : PolyFormula (AMod A) ℕ} (hsupp : ∀ r : A, AMod.dist r ∈ φ.modalIndices → r.val ∈ B) :
    (φ.mapMod (retractAMod b₀)).mapMod (embAMod hBA) = φ := by
  have hpt : ∀ i ∈ φ.modalIndices, embAMod hBA (retractAMod b₀ i) = i := fun i hi ↦ by
    cases i with | univ => rfl | dist r => simp [retractAMod, hsupp r hi, embAMod]
  induction φ with
  | var _ | bot => rfl
  | imp ψ χ ih₁ ih₂ =>
    exact congrArg₂ PolyFormula.imp
      (ih₁ (fun r hr ↦ hsupp r (.inl hr)) (fun i hi ↦ hpt i (.inl hi)))
      (ih₂ (fun r hr ↦ hsupp r (.inr hr)) (fun i hi ↦ hpt i (.inr hi)))
  | dia i ψ ih =>
    exact congrArg₂ PolyFormula.dia (hpt i (Set.mem_insert i _))
      (ih (fun r hr ↦ hsupp r (Set.mem_insert_of_mem i hr))
        (fun j hj ↦ hpt j (Set.mem_insert_of_mem i hj)))

private lemma metrAx_image_embAMod {B A : Set ℝ} (hBA : B ⊆ A) :
    (MetrAx B).image (PolyFormula.mapMod (embAMod hBA)) ⊆ MetrAx A := by
  rintro _ ⟨ψ, hψ, rfl⟩; rw [metrAx_def] at hψ ⊢
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hψ ⊢
  rcases hψ with (rfl | rfl | rfl) | ⟨r, rfl | rfl | ⟨l, hl, rfl⟩⟩
  · exact .inl (.inl (by simp [p0_def, embAMod]))
  · exact .inl (.inr (.inl (by simp [p0_def, embAMod])))
  · exact .inl (.inr (.inr (by simp [p0_def, embAMod])))
  · exact .inr ⟨⟨r.val, hBA r.property⟩, .inl (by simp [p0_def, embAMod])⟩
  · exact .inr ⟨⟨r.val, hBA r.property⟩, .inr (.inl (by simp [p0_def, embAMod]))⟩
  · let lA : List A := l.map fun t ↦ ⟨t.val, hBA t.property⟩
    refine .inr ⟨⟨r.val, hBA r.property⟩, .inr (.inr ⟨lA, ?_, ?_⟩)⟩
    · simpa [lA, List.map_map, Function.comp_def] using hl
    · simp [p0_def, lA, List.map_map, Function.comp_def, embAMod]

private lemma mapMod_embAMod_mem_logicAdd {B A : Set ℝ} (hBA : B ⊆ A) (a : A) (haB : a.val ∈ B)
    {ψ : PolyFormula (AMod B) ℕ} (hψ : ψ ∈ logicAdd (MetrLogic B) (ACon B ⟨a.val, haB⟩)) :
    ψ.mapMod (embAMod hBA) ∈ logicAdd (MetrLogic A) (ACon A a) := by
  rw [metrLogic_def, logicAdd_normalLogicGen_eq, mem_normalLogicGen_iff] at hψ ⊢
  refine derives_mapMod ?_ hψ
  rintro _ ⟨χ, hχ | hχ, rfl⟩
  · exact Set.mem_union_left _ (metrAx_image_embAMod hBA ⟨χ, hχ, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hχ]
    exact Set.mem_union_right _ (by simp [ACon_def, conSymm_def, p0_def, embAMod])

private lemma ulift_metricAConnected.{u} {W : Type} [MetricSpace W] {a : ℝ}
    (hconn : MetricAConnected W a) : MetricAConnected (ULift.{u} W) a := by
  rw [metricAConnected_iff, frameConnected_iff] at hconn ⊢
  intro x y
  have hlift : ∀ {u v : W},
      Relation.ReflTransGen (fun p q ↦ metricRel W a p q ∨ metricRel W a q p) u v →
      Relation.ReflTransGen
        (fun p q : ULift.{u} W ↦ metricRel (ULift.{u} W) a p q ∨ metricRel (ULift.{u} W) a q p)
        (ULift.up u) (ULift.up v) := by
    intro u v h; induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (by simpa only [metricRel_iff, ULift.dist_up_up] using hbc)
  simpa using hlift (hconn x.down y.down)

private lemma isPMorphism_ulift_down_metricAFrame.{u} (W : Type) [MetricSpace W] (A : Set ℝ) :
    IsPMorphism (metricAFrame (ULift.{u} W) A) (metricAFrame W A) ULift.down := by
  rw [isPMorphism_iff]
  refine ⟨fun i x y h ↦ ?_, fun i x u h ↦ ⟨ULift.up u, ?_, rfl⟩⟩
  · cases i
    · exact h
    · simp only [metricAFrame_dist, metricRel_iff, ULift.dist_eq] at h ⊢; exact h
  · cases i
    · exact h
    · simp only [metricAFrame_dist, metricRel_iff, ULift.dist_eq] at h ⊢; exact h

/-- Soundness and completeness of $\mathrm{Metr}(A) + \mathrm{Con}_a$ with respect to all finite
$a$-connected metric spaces in `Type u`, for any set $A$ of positive real numbers and $a \in A$. -/
theorem finite_aConnected_metric_completeness.{u} {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r)
    (a : A) (φ : PolyFormula (AMod A) ℕ) :
    (∀ (X : Type u) [MetricSpace X] [Finite X],
      MetricAConnected X a.val → ValidOnFrame (metricAFrame X A) φ) ↔
      φ ∈ logicAdd (MetrLogic A) (ACon A a) := by
  refine ⟨fun hvalid ↦ ?_, fun hφ X _ _ hconn ↦ metrLogic_add_con_sound hA a hφ X hconn⟩
  by_contra hnot
  let B : Set ℝ := insert a.val {r | ∃ hr : r ∈ A, AMod.dist ⟨r, hr⟩ ∈ φ.modalIndices}
  have hBA : B ⊆ A := by rintro r (rfl | ⟨hr, _⟩) <;> [exact a.property; exact hr]
  have hBfin : B.Finite := by
    let proj : AMod A → ℝ := fun i ↦ match i with | .univ => a.val | .dist r => r.val
    refine ((φ.finite_modalIndices.image proj).insert a.val).subset ?_
    rintro r (rfl | ⟨hr, hmem⟩)
    · exact Set.mem_insert a.val _
    · exact Set.mem_insert_of_mem a.val ⟨AMod.dist ⟨r, hr⟩, hmem, rfl⟩
  have hBpos : ∀ r ∈ B, 0 < r := fun r hr ↦ hA r (hBA hr)
  let aB : B := ⟨a.val, Set.mem_insert a.val _⟩
  let φB : PolyFormula (AMod B) ℕ := φ.mapMod (retractAMod aB)
  have hφB_eq : φB.mapMod (embAMod hBA) = φ :=
    mapMod_embAMod_retractAMod hBA aB fun r hr ↦ Set.mem_insert_of_mem _ ⟨r.property, hr⟩
  have hφB_not : φB ∉ logicAdd (MetrLogic B) (ACon B aB) := fun hmem ↦
    hnot (hφB_eq ▸ mapMod_embAMod_mem_logicAdd hBA a (Set.mem_insert a.val _) hmem)
  have hφB_nn : φB.neg.neg ∉ logicAdd (MetrLogic B) (ACon B aB) := by
    rw [metrLogic_def, logicAdd_normalLogicGen_eq] at hφB_not ⊢
    exact not_mem_neg_neg_of_not_mem hφB_not
  obtain ⟨W, F, hWfin, _, hFuniv, hFdist, hFtri, hFconn, _, hsat⟩ :=
    fmp_metrLogic_add_con hBfin hBpos aB hφB_nn
  have hgen : ∀ x y : W, Relation.ReflTransGen (fun u v ↦ ∃ r : B, F (.dist r) u v) x y := by
    intro x y; induction hFconn x y with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨aB, hbc.elim id fun hcb ↦ (hFdist aB).2 _ _ hcb⟩
  obtain ⟨m, hmR, _⟩ := exists_metricSpace_of_metrFrame hBfin hBpos (fun r ↦ F (.dist r))
    (fun r x ↦ (hFdist r).1 x) (fun r x y ↦ (hFdist r).2 x y)
    (fun l r hs x y hrel ↦ hFtri l r hs x y ((relListAux_iff_relList _ l x y).mp hrel)) hgen
  let instMW : MetricSpace W := m
  have : Finite W := hWfin
  have hF_eq : F = metricAFrame W B := by
    funext i x y; cases i with | univ => simp [hFuniv] | dist r => exact propext (hmR r x y)
  have hWconn : MetricAConnected W a.val := by
    rw [metricAConnected_iff]; convert hFconn using 1; rw [hF_eq]; rfl
  obtain ⟨V₀, w₀, hw₀⟩ := satisfiableOnFrame_iff.mp hsat
  rw [satisfies_neg, hF_eq] at hw₀
  have hframe_emb : (fun j ↦ metricAFrame W A (embAMod hBA j)) = metricAFrame W B := by
    funext j x y; cases j <;> rfl
  have hnot_satW : ¬ Satisfies (metricAFrame W A) V₀ w₀ φ := by
    rwa [← hφB_eq, satisfies_mapMod, hframe_emb]
  have hpm := isPMorphism_ulift_down_metricAFrame.{u} W A
  exact hnot_satW ((hpm.satisfies_iff V₀ (ULift.up w₀) φ).mp
    (hvalid (ULift.{u} W) (ulift_metricAConnected.{u} hWconn)
      (fun p ↦ ULift.down ⁻¹' V₀ p) (ULift.up w₀)))

/-- Soundness and completeness of $\mathrm{Metr}(A) + \mathrm{Con}_a$ with respect to all
$a$-connected metric spaces in `Type u`, for any set $A$ of positive real numbers and $a \in A$. -/
theorem aConnected_metric_completeness.{u} {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r)
    (a : A) (φ : PolyFormula (AMod A) ℕ) :
    (∀ (X : Type u) [MetricSpace X],
      MetricAConnected X a.val → ValidOnFrame (metricAFrame X A) φ) ↔
      φ ∈ logicAdd (MetrLogic A) (ACon A a) :=
  ⟨fun hvalid ↦ (finite_aConnected_metric_completeness.{u} hA a φ).mp
    fun X _ _ hconn ↦ hvalid X hconn,
   fun hφ X _ hconn ↦ metrLogic_add_con_sound hA a hφ X hconn⟩

/-- For any set $A$ of positive real numbers and $a \in A$, the $A$-logic of the class of all
$a$-connected metric spaces, as well as that of all finite $a$-connected metric spaces, equals
$\mathrm{Metr}(A) + \mathrm{Con}_a$. -/
theorem thm_r_conn_compl.{u} {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r) (a : A) :
    {φ : PolyFormula (AMod A) ℕ | ∀ (X : Type u) [MetricSpace X],
      MetricAConnected X a.val → ValidOnFrame (metricAFrame X A) φ} =
      logicAdd (MetrLogic A) (ACon A a) ∧
    {φ : PolyFormula (AMod A) ℕ | ∀ (X : Type u) [MetricSpace X] [Finite X],
      MetricAConnected X a.val → ValidOnFrame (metricAFrame X A) φ} =
      logicAdd (MetrLogic A) (ACon A a) :=
  ⟨Set.ext fun φ ↦ aConnected_metric_completeness.{u} hA a φ,
   Set.ext fun φ ↦ finite_aConnected_metric_completeness.{u} hA a φ⟩

/-- Finite model property of $\mathrm{Metr}(A) + \mathrm{Con}_a$ for arbitrary (including infinite)
sets $A$ of positive real numbers: a formula belongs to $\mathrm{Metr}(A) + \mathrm{Con}_a$ if and
only if it is valid on every finite frame of $\mathrm{Metr}(A) + \mathrm{Con}_a$. -/
theorem fmp_metrLogic_add_con_infinite.{u} {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r)
    (a : A) (φ : PolyFormula (AMod A) ℕ) :
    (∀ (W : Type u) (F : AMod A → W → W → Prop), Finite W →
      ValidSetOnFrame F (logicAdd (MetrLogic A) (ACon A a)) → ValidOnFrame F φ) ↔
      φ ∈ logicAdd (MetrLogic A) (ACon A a) :=
  ⟨fun h ↦ (finite_aConnected_metric_completeness.{u} hA a φ).mp fun X _ hfin hconn ↦
    h X (metricAFrame X A) hfin fun _ hψ ↦ metrLogic_add_con_sound hA a hψ X hconn,
   fun hφ _ _ _ hF ↦ hF φ hφ⟩

end GraphConnectedCompleteness

/-! ### Suitable Frames and Completeness of `S4UC_{<1}` -/

section SuitableFrames

/-- Kripke frame `(W, ≤, S, W × W)` for the language `ADiaMod {1}` interpreting `.univ` as the
universal relation, `.closure` as the preorder `(· ≤ ·)`, and `.dist _` as `S`. -/
def s4uc1Frame (W : Type*) [Preorder W] (S : W → W → Prop) :
    ADiaMod {(1 : ℝ)} → W → W → Prop
  | .univ => fun _ _ ↦ True | .closure => (· ≤ ·) | .dist _ => S

lemma s4uc1Frame_def (W : Type*) [Preorder W] (S : W → W → Prop) (i : ADiaMod {(1 : ℝ)}) :
    s4uc1Frame W S i = match i with
      | .univ => fun _ _ ↦ True | .closure => (· ≤ ·) | .dist _ => S := by cases i <;> rfl
@[simp, grind =] theorem s4uc1Frame_univ (W : Type*) [Preorder W] (S : W → W → Prop) :
    s4uc1Frame W S .univ = fun _ _ ↦ True := rfl
@[simp, grind =] theorem s4uc1Frame_closure (W : Type*) [Preorder W] (S : W → W → Prop) :
    s4uc1Frame W S .closure = (· ≤ ·) := rfl
@[simp, grind =] theorem s4uc1Frame_dist (W : Type*) [Preorder W] (S : W → W → Prop)
    (r : ({(1 : ℝ)} : Set ℝ)) : s4uc1Frame W S (.dist r) = S := rfl

/-- An `S4UC_{<1}`-frame `(W, ≤, S)` is *suitable* if it validates `S4UC1Logic` and `(W, ≤)` is a
quasipark. -/
def IsSuitableFrame (W : Type*) [Preorder W] (S : W → W → Prop) : Prop :=
  ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic ∧ IsQuasipark W

lemma isSuitableFrame_def (W : Type*) [Preorder W] (S : W → W → Prop) :
    IsSuitableFrame W S = (ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic ∧ IsQuasipark W) := rfl
@[simp, grind =] theorem isSuitableFrame_iff {W : Type*} [Preorder W] {S : W → W → Prop} :
    IsSuitableFrame W S ↔ ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic ∧ IsQuasipark W := Iff.rfl

/-- Every quasipark `(W, ≤)` is graph-connected with respect to `(· ≤ ·)`. -/
theorem IsQuasipark.frameConnected {W : Type*} [Preorder W] (hQ : IsQuasipark W) :
    FrameConnected (· ≤ · : W → W → Prop) := by
  rw [frameConnected_iff]
  by_cases hne : Nonempty W
  · obtain ⟨n, hn, r, d, hcov, _, _, _, _, hbridge⟩ := hQ.decomposition
    let E : W → W → Prop := fun u v ↦ u ≤ v ∨ v ≤ u
    have hsymm_rt : ∀ {u v : W}, Relation.ReflTransGen E u v → Relation.ReflTransGen E v u := by
      intro u v h; induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact Relation.ReflTransGen.trans (r := E) (.single hbc.symm) ih
    have hchain : ∀ m : ℕ, (hm : m < n) → Relation.ReflTransGen E (r ⟨0, hn⟩) (r ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => intro _; exact .refl
      | succ m ih =>
        intro hm; let k : Fin (n - 1) := ⟨m, by omega⟩
        exact ((ih (by omega)).tail (Or.inl (hbridge k).1.le)).tail (Or.inr (hbridge k).2.le)
    intro x y
    obtain ⟨i, hri⟩ := hcov x; obtain ⟨j, hrj⟩ := hcov y
    have hx0 : Relation.ReflTransGen E x (r ⟨0, hn⟩) :=
      Relation.ReflTransGen.trans (r := E) (.single (Or.inr (Set.mem_Ici.mp hri)))
        (hsymm_rt (hchain i.val i.isLt))
    exact Relation.ReflTransGen.trans (r := E) hx0
      ((hchain j.val j.isLt).tail (Or.inl (Set.mem_Ici.mp hrj)))
  · exact fun x ↦ False.elim (hne ⟨x⟩)

/-- If `(W, ≤, S)` validates `S4UC1Logic`, then `S` is reflexive, symmetric, and closed under
post-composition with `(· ≤ ·)`. -/
theorem s4uc1Frame_conditions_of_validSetOnFrame {W : Type*} [Preorder W]
    {S : W → W → Prop} (hvalid : ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic) :
    (∀ a, S a a) ∧ (∀ a b, S a b → S b a) ∧ (∀ a b c, S a b → b ≤ c → S a c) := by
  let r1 : ({(1 : ℝ)} : Set ℝ) := ⟨1, rfl⟩
  have hax : ∀ ψ ∈ S4UC1Ax, ValidOnFrame (s4uc1Frame W S) ψ := fun ψ hψ ↦
    hvalid ψ (by rw [s4UC1Logic_def]; exact subset_normalLogicGen S4UC1Ax hψ)
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a b c hab hbc ↦ ?_⟩
  · have hsat := hax (PolyFormula.imp p0 (.dia (.dist r1) p0)) (by
      rw [s4UC1Ax_def, metrDiaAx_def]
      refine .inl (.inl (.inl ⟨p0.imp (.dia (.dist r1) p0), ?_, by simp [p0_def]⟩))
      rw [metrAx_def]; exact .inr ⟨r1, .inr (.inr ⟨[], by simp [r1], rfl⟩)⟩) (fun _ ↦ {a}) a
    simp only [p0_def, satisfies_imp, satisfies_var, satisfies_dia, s4uc1Frame_dist,
      Set.mem_singleton_iff] at hsat
    obtain ⟨v, hav, rfl⟩ := hsat trivial; exact hav
  · have hsat := hax (PolyFormula.imp p0 (.box (.dist r1) (.dia (.dist r1) p0))) (by
      rw [s4UC1Ax_def, metrDiaAx_def]
      refine .inl (.inl (.inl
        ⟨p0.imp (.box (.dist r1) (.dia (.dist r1) p0)), ?_, by simp [p0_def]⟩))
      rw [metrAx_def]; exact .inr ⟨r1, .inr (.inl rfl)⟩) (fun _ ↦ {a}) a
    simp only [p0_def, satisfies_imp, satisfies_var, satisfies_box, satisfies_dia,
      s4uc1Frame_dist, Set.mem_singleton_iff] at hsat
    obtain ⟨v, hbv, rfl⟩ := hsat trivial b hab; exact hbv
  · have hsat := hax (PolyFormula.imp (.dia (.dist r1) (.dia .closure p0)) (.dia (.dist r1) p0))
      (by rw [s4UC1Ax_def, metrDiaAx_def]; exact .inl (.inr ⟨r1, rfl⟩)) (fun _ ↦ {c}) a
    simp only [p0_def, satisfies_imp, satisfies_dia, s4uc1Frame_dist, s4uc1Frame_closure,
      satisfies_var, Set.mem_singleton_iff] at hsat
    obtain ⟨v, hav, rfl⟩ := hsat ⟨b, hab, c, hbc, rfl⟩; exact hav

private lemma list_singleton_sum_eq_length_mul {r : ℝ} (l : List ({r} : Set ℝ)) :
    (l.map Subtype.val).sum = (l.length : ℝ) * r := by
  induction l with
  | nil => simp
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Set.mem_singleton_iff.mp t.property, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Conversely, if `S` is reflexive, symmetric, and closed under post-composition with `(· ≤ ·)`,
and `(W, ≤)` is graph-connected, then `s4uc1Frame W S` validates `S4UC1Logic`. -/
theorem validSetOnFrame_s4uc1Logic_of_conditions {W : Type*} [Preorder W]
    {S : W → W → Prop} (hrefl : ∀ a, S a a) (hsymm : ∀ a b, S a b → S b a)
    (hcomp : ∀ a b c, S a b → b ≤ c → S a c)
    (hconn : FrameConnected (· ≤ · : W → W → Prop)) :
    ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic := by
  intro φ hφ; rw [s4UC1Logic_def, mem_normalLogicGen_iff] at hφ
  refine soundness_of_validOnFrame ?_ hφ
  intro ψ hψ; rw [s4UC1Ax_def] at hψ
  rcases hψ with hmetr | hcon
  · rw [metrDiaAx_def] at hmetr
    simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at hmetr
    rcases hmetr with (⟨χ, hχ, rfl⟩ | (rfl | rfl | rfl)) | ⟨r, rfl⟩
    · rw [metrAx_def] at hχ
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hχ
      rcases hχ with (rfl | rfl | rfl) | ⟨r, rfl | rfl | ⟨l, hl, rfl⟩⟩
      · intro V w; simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_var,
          PolyFormula.mapMod_box, PolyFormula.mapMod_dia, AMod.toADiaMod_univ, satisfies_imp,
          satisfies_var, satisfies_box, satisfies_dia, s4uc1Frame_univ, true_and]
        exact fun hw _ _ ↦ ⟨w, hw⟩
      · intro V w; simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_var,
          PolyFormula.mapMod_dia, AMod.toADiaMod_univ, satisfies_imp, satisfies_var,
          satisfies_dia, s4uc1Frame_univ, true_and]; exact fun hw ↦ ⟨w, hw⟩
      · intro V w; simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_dia,
          PolyFormula.mapMod_var, AMod.toADiaMod_univ, satisfies_imp, satisfies_dia,
          s4uc1Frame_univ, true_and, satisfies_var]; rintro ⟨_, v, hv⟩; exact ⟨v, hv⟩
      · intro V w; simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_dia,
          PolyFormula.mapMod_var, AMod.toADiaMod_dist, AMod.toADiaMod_univ, satisfies_imp,
          satisfies_dia, s4uc1Frame_dist, s4uc1Frame_univ, true_and, satisfies_var]
        rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
      · intro V w; simp only [p0_def, PolyFormula.mapMod_imp, PolyFormula.mapMod_var,
          PolyFormula.mapMod_box, PolyFormula.mapMod_dia, AMod.toADiaMod_dist, satisfies_imp,
          satisfies_var, satisfies_box, satisfies_dia, s4uc1Frame_dist]
        exact fun hw v hv ↦ ⟨w, hsymm w v hv, hw⟩
      · rw [list_singleton_sum_eq_length_mul, mul_one, Set.mem_singleton_iff.mp r.property] at hl
        have hlen : l.length ≤ 1 := by exact_mod_cast hl
        intro V w; cases l with
        | nil =>
          simp only [p0_def, List.map_nil, PolyFormula.diaList_nil, PolyFormula.mapMod_imp,
            PolyFormula.mapMod_var, PolyFormula.mapMod_dia, AMod.toADiaMod_dist, satisfies_imp,
            satisfies_var, satisfies_dia, s4uc1Frame_dist]; exact fun hw ↦ ⟨w, hrefl w, hw⟩
        | cons t tl => cases tl with
          | nil =>
            simp only [p0_def, List.map_cons, List.map_nil, PolyFormula.diaList_cons,
              PolyFormula.diaList_nil, PolyFormula.mapMod_imp, PolyFormula.mapMod_dia,
              PolyFormula.mapMod_var, AMod.toADiaMod_dist, satisfies_imp, satisfies_dia,
              s4uc1Frame_dist, satisfies_var]; exact id
          | cons _ _ => simp at hlen
    · intro V w; simp only [p0_def, satisfies_imp, satisfies_var, satisfies_dia,
        s4uc1Frame_closure]; exact fun hw ↦ ⟨w, le_rfl, hw⟩
    · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, s4uc1Frame_closure, satisfies_var]
      rintro ⟨u, hwu, v, huv, hv⟩; exact ⟨v, hwu.trans huv, hv⟩
    · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, s4uc1Frame_closure,
        s4uc1Frame_univ, true_and, satisfies_var]; rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
    · intro V w; simp only [p0_def, satisfies_imp, satisfies_dia, s4uc1Frame_dist,
        s4uc1Frame_closure, satisfies_var]; rintro ⟨z, hwz, v, hzv, hv⟩
      exact ⟨v, hcomp w z v hwz hzv, hv⟩
  · rw [Set.mem_singleton_iff.mp hcon]
    exact (frameConnected_iff_validOnFrame_conTop (s4uc1Frame_univ W S) fun _ ↦ le_rfl).mp hconn

/-- Complete relational characterization of `S4UC1Logic` validity on `s4uc1Frame W S`. -/
theorem validSetOnFrame_s4uc1Logic_iff {W : Type*} [Preorder W] {S : W → W → Prop} :
    ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic ↔
      (∀ a, S a a) ∧ (∀ a b, S a b → S b a) ∧
        (∀ a b c, S a b → b ≤ c → S a c) ∧ FrameConnected (· ≤ · : W → W → Prop) := by
  refine ⟨fun hvalid ↦ ?_, fun ⟨hrefl, hsymm, hcomp, hconn⟩ ↦
    validSetOnFrame_s4uc1Logic_of_conditions hrefl hsymm hcomp hconn⟩
  obtain ⟨hrefl, hsymm, hcomp⟩ := s4uc1Frame_conditions_of_validSetOnFrame hvalid
  have hcon_mem : conTop .univ .closure ∈ S4UC1Logic := by
    rw [s4UC1Logic_def]; exact subset_normalLogicGen S4UC1Ax (by rw [s4UC1Ax_def]; exact .inr rfl)
  exact ⟨hrefl, hsymm, hcomp,
    (frameConnected_iff_validOnFrame_conTop (s4uc1Frame_univ W S) fun _ ↦ le_rfl).mpr
      (hvalid _ hcon_mem)⟩

/-- On any `S4UC1Logic`-frame `(W, ≤, S)`, the preorder `(· ≤ ·)` is included in `S`, every
principal upset is an `S`-clique, and `S` is upward monotone in both arguments. -/
theorem s4uc1Frame_props {W : Type*} [Preorder W] {S : W → W → Prop}
    (hvalid : ValidSetOnFrame (s4uc1Frame W S) S4UC1Logic) :
    (∀ a b, a ≤ b → S a b) ∧ (∀ a b c, a ≤ b → a ≤ c → S b c) ∧
      (∀ a a' b b', a ≤ a' → b ≤ b' → S a b → S a' b') := by
  obtain ⟨hrefl, hsymm, hcomp⟩ := s4uc1Frame_conditions_of_validSetOnFrame hvalid
  exact ⟨fun _ _ ↦ le_imp_rel_of_s4uc1 hrefl hcomp,
    fun _ _ _ ↦ upset_isClique_of_s4uc1 hrefl hsymm hcomp,
    fun _ _ _ _ ↦ rel_mono_of_s4uc1 hsymm hcomp⟩

private lemma s4uc1Logic_eq_logicAdd :
    S4UC1Logic = logicAdd (MetrDiaLogic {(1 : ℝ)}) (ADiaCon {(1 : ℝ)} .closure) := by
  rw [s4UC1Logic_def, s4UC1Ax_def, metrDiaLogic_def, ADiaCon_closure, logicAdd_normalLogicGen_eq]

/-- Soundness and completeness of $\mathrm{S4UC}_{<1}$ with respect to suitable quasipark frames
in `Type u`. -/
theorem s4uc1_suitable_completeness.{u} (φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) :
    (∀ (W : Type u) [Preorder W] (S : W → W → Prop),
      IsSuitableFrame W S → ValidOnFrame (s4uc1Frame W S) φ) ↔
      φ ∈ S4UC1Logic := by
  refine ⟨fun hvalid ↦ ?_, fun hφ W _ S hsuit ↦ hsuit.1 φ hφ⟩
  by_contra hnot
  have hnn : φ.neg.neg ∉ logicAdd (MetrDiaLogic {(1 : ℝ)}) (ADiaCon {(1 : ℝ)} .closure) := by
    rw [← s4uc1Logic_eq_logicAdd]; rw [s4UC1Logic_def] at hnot ⊢
    exact not_mem_neg_neg_of_not_mem hnot
  have hpos1 : ∀ r ∈ ({(1 : ℝ)} : Set ℝ), 0 < r := fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr]; exact one_pos
  obtain ⟨X, F, hXfin, hXne, hFuniv, hFcl_refl, hFcl_trans, hFdist, _, hFconn, _, hsat⟩ :=
    fmp_metrDiaLogic_add_con (Set.finite_singleton 1) hpos1 .closure hnn
  let instPreX : Preorder X := { le := F .closure, le_refl := hFcl_refl, le_trans := hFcl_trans }
  have : Finite X := hXfin; have : Nonempty X := hXne
  let r1 : ({(1 : ℝ)} : Set ℝ) := ⟨1, rfl⟩
  let T : X → X → Prop := F (.dist r1)
  have hF_eq : F = @s4uc1Frame X instPreX T := by
    funext i x y; cases i with
    | univ => simp [hFuniv] | closure => rfl
    | dist r => rw [Subsingleton.elim r r1]; rfl
  obtain ⟨W₀, instW₀, f₀, hW₀_park, hf₀_surj, hf₀_mono, hf₀_back⟩ :=
    @exists_quasipark_pMorphism.{0} X instPreX hXfin hXne hFconn
  let instPreW₀ : Preorder W₀ := instW₀
  let W : Type u := ULift.{u} W₀
  have hW_park : IsQuasipark W :=
    (isQuasipark_iff_of_orderIso { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }).mpr hW₀_park
  let f : W → X := fun w ↦ f₀ w.down
  have hf_surj : Function.Surjective f := hf₀_surj.comp Equiv.ulift.surjective
  let S : W → W → Prop := fun a b ↦ T (f a) (f b)
  have hpm : IsPMorphism (s4uc1Frame W S) (@s4uc1Frame X instPreX T) f := by
    rw [isPMorphism_iff]; refine ⟨fun i a b hab ↦ ?_, fun i a y' hay' ↦ ?_⟩
    · cases i with | univ => trivial | closure => exact hf₀_mono a.down b.down hab | dist _ =>
        exact hab
    · cases i with
      | univ => obtain ⟨b, rfl⟩ := hf_surj y'; exact ⟨b, trivial, rfl⟩
      | closure =>
        obtain ⟨b₀, hab₀, rfl⟩ := hf₀_back a.down y' hay'; exact ⟨ULift.up b₀, hab₀, rfl⟩
      | dist _ => obtain ⟨b, rfl⟩ := hf_surj y'; exact ⟨b, hay', rfl⟩
  have hsuit : IsSuitableFrame W S :=
    ⟨validSetOnFrame_s4uc1Logic_of_conditions (fun a ↦ (hFdist r1).1 (f a))
      (fun a b hab ↦ (hFdist r1).2.1 (f a) (f b) hab)
      (fun a b c hab hbc ↦ (hFdist r1).2.2 (f a) (f b) (f c) hab (hf₀_mono b.down c.down hbc))
      hW_park.frameConnected, hW_park⟩
  have hF_valid_φ : ValidOnFrame F φ := by
    rw [hF_eq]; exact hpm.validOnFrame_of_surjective hf_surj (hvalid W S hsuit)
  obtain ⟨V₀, x₀, hx₀⟩ := satisfiableOnFrame_iff.mp hsat
  exact hx₀ (hF_valid_φ V₀ x₀)

end SuitableFrames

/-! ### Completeness for Connected and Connected Compact Metric Spaces -/

section TopologicalConnectedCompleteness

/-- Soundness and completeness of $\mathrm{S4UC}_{<1}$ with respect to all connected compact metric
spaces in `Type u`. -/
theorem s4uc1_connected_compact_metric_completeness.{u}
    (φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) :
    (∀ (X : Type u) [MetricSpace X] [ConnectedSpace X] [CompactSpace X],
      TopMetricValidOnSpace X {(1 : ℝ)} φ) ↔ φ ∈ S4UC1Logic := by
  refine ⟨fun hvalid ↦ (s4uc1_suitable_completeness.{0} φ).mp fun W _ S hsuit V w₀ ↦ ?_,
    fun hφ X _ _ _ ↦ s4uc1Logic_sound_connectedMetricSpace hφ X⟩
  have : Nonempty W := ⟨w₀⟩; have : Finite W := hsuit.2.1
  obtain ⟨hrefl, hsymm, hcomp⟩ := s4uc1Frame_conditions_of_validSetOnFrame hsuit.1
  obtain ⟨X₀, m₀, hconn₀, hcomp₀, f₀, hsurj₀, hcp₀, hpm₀⟩ :=
    exists_connected_compact_metricSpace_of_suitableFrame W hsuit.2 S hrefl hsymm hcomp
  let instMX₀ : MetricSpace X₀ := m₀
  have : ConnectedSpace X₀ := hconn₀; have : CompactSpace X₀ := hcomp₀
  let X : Type u := ULift.{u} X₀
  have : ConnectedSpace X :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  have : CompactSpace X := Homeomorph.ulift.symm.compactSpace
  let f : X → W := fun x ↦ f₀ x.down
  have hf_surj : Function.Surjective f := hsurj₀.comp Equiv.ulift.surjective
  have hf_cp : ∀ a : W, closure (f ⁻¹' {a}) = f ⁻¹' Set.Iic a := fun a ↦ by
    change closure (Homeomorph.ulift ⁻¹' (f₀ ⁻¹' {a})) = Homeomorph.ulift ⁻¹' (f₀ ⁻¹' Set.Iic a)
    rw [← Homeomorph.ulift.preimage_closure, hcp₀.closure_preimage_singleton a]
  have hf_pm : ∀ r : ({(1 : ℝ)} : Set ℝ), IsPMorphism (fun (_ : Unit) ↦ metricRel X r.val)
      (fun (_ : Unit) ↦ s4uc1Frame W S (.dist r)) f := fun r ↦ by
    rw [Set.mem_singleton_iff.mp r.property, s4uc1Frame_dist, isPMorphism_iff]
    refine ⟨fun _ x y hxy ↦ ?_, fun _ x b hxb ↦ ?_⟩
    · rw [metricRel_iff, ULift.dist_eq] at hxy; exact hpm₀.forth (i := ()) hxy
    · obtain ⟨y₀, hy₀, rfl⟩ := hpm₀.back (i := ()) (w := x.down) hxb
      refine ⟨ULift.up y₀, ?_, rfl⟩; rw [metricRel_iff, ULift.dist_eq]; exact hy₀
  obtain ⟨x₀, hx₀⟩ := hf_surj w₀
  have hsat := hvalid X (fun p ↦ f ⁻¹' V p) x₀
  rwa [topMetricSatisfies_iff_of_cpMorphism_pMorphism
    (s4uc1Frame_univ W S) (s4uc1Frame_closure W S) hf_surj hf_cp hf_pm V x₀ φ, hx₀] at hsat

/-- Soundness and completeness of $\mathrm{S4UC}_{<1}$ with respect to all connected metric spaces
in `Type u`. -/
theorem s4uc1_connected_metric_completeness.{u}
    (φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) :
    (∀ (X : Type u) [MetricSpace X] [ConnectedSpace X],
      TopMetricValidOnSpace X {(1 : ℝ)} φ) ↔ φ ∈ S4UC1Logic :=
  ⟨fun hvalid ↦ (s4uc1_connected_compact_metric_completeness.{u} φ).mp fun X _ _ _ ↦ hvalid X,
   fun hφ X _ _ ↦ s4uc1Logic_sound_connectedMetricSpace hφ X⟩

/-- In the language with the topological closure modality, universal modality, and a single
distance modality, the logic of all connected metric spaces, as well as the logic of all connected
compact metric spaces, equals $\mathrm{S4UC}_{<1}$. -/
theorem thm_top_conn_compl.{u} :
    {φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ |
      ∀ (X : Type u) [MetricSpace X] [ConnectedSpace X],
        TopMetricValidOnSpace X {(1 : ℝ)} φ} = S4UC1Logic ∧
    {φ : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ |
      ∀ (X : Type u) [MetricSpace X] [ConnectedSpace X] [CompactSpace X],
        TopMetricValidOnSpace X {(1 : ℝ)} φ} = S4UC1Logic :=
  ⟨Set.ext s4uc1_connected_metric_completeness.{u},
   Set.ext s4uc1_connected_compact_metric_completeness.{u}⟩

/-- Canonical modality-index bijection from `ADiaMod {r}` to `ADiaMod {1}` sending `.dist _` to
`.dist ⟨1, rfl⟩`. -/
def rescaleADiaMod (r : ℝ) : ADiaMod {r} → ADiaMod {(1 : ℝ)}
  | .univ => .univ | .closure => .closure | .dist _ => .dist ⟨1, rfl⟩

lemma rescaleADiaMod_def (r : ℝ) (i : ADiaMod {r}) :
    rescaleADiaMod r i = match i with
      | .univ => .univ | .closure => .closure | .dist _ => .dist ⟨1, rfl⟩ := by cases i <;> rfl
@[simp, grind =] theorem rescaleADiaMod_univ (r : ℝ) : rescaleADiaMod r .univ = .univ := rfl
@[simp, grind =] theorem rescaleADiaMod_closure (r : ℝ) :
    rescaleADiaMod r .closure = .closure := rfl
@[simp, grind =] theorem rescaleADiaMod_dist (r : ℝ) (t : ({r} : Set ℝ)) :
    rescaleADiaMod r (.dist t) = .dist ⟨1, rfl⟩ := rfl

private def scaleAMod (r s : ℝ) : AMod {r} → AMod {s}
  | .univ => .univ | .dist _ => .dist ⟨s, rfl⟩

private def unscaleADiaMod (r : ℝ) : ADiaMod {(1 : ℝ)} → ADiaMod {r}
  | .univ => .univ | .closure => .closure | .dist _ => .dist ⟨r, rfl⟩

private lemma mapMod_unscale_rescale (r : ℝ) (φ : PolyFormula (ADiaMod {r}) ℕ) :
    (φ.mapMod (rescaleADiaMod r)).mapMod (unscaleADiaMod r) = φ := by
  rw [PolyFormula.mapMod_comp]
  have hcomp : unscaleADiaMod r ∘ rescaleADiaMod r = id := by
    funext i; cases i with
    | univ | closure => rfl
    | dist t => exact congrArg ADiaMod.dist (Subsingleton.elim _ t)
  rw [hcomp, PolyFormula.mapMod_id]

private lemma metrAx_singleton_image_scaleAMod {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (MetrAx {r}).image (PolyFormula.mapMod (scaleAMod r s)) ⊆ MetrAx {s} := by
  rintro _ ⟨ψ, hψ, rfl⟩; rw [metrAx_def] at hψ ⊢
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hψ ⊢
  rcases hψ with (rfl | rfl | rfl) | ⟨t, rfl | rfl | ⟨l, hl, rfl⟩⟩
  · exact .inl (.inl (by simp [p0_def, scaleAMod]))
  · exact .inl (.inr (.inl (by simp [p0_def, scaleAMod])))
  · exact .inl (.inr (.inr (by simp [p0_def, scaleAMod])))
  · exact .inr ⟨⟨s, rfl⟩, .inl (by simp [p0_def, scaleAMod])⟩
  · exact .inr ⟨⟨s, rfl⟩, .inr (.inl (by simp [p0_def, scaleAMod]))⟩
  · rw [list_singleton_sum_eq_length_mul, Set.mem_singleton_iff.mp t.property] at hl
    let ls : List ({s} : Set ℝ) := l.map fun _ ↦ ⟨s, rfl⟩
    refine .inr ⟨⟨s, rfl⟩, .inr (.inr ⟨ls, ?_, ?_⟩)⟩
    · rw [list_singleton_sum_eq_length_mul]; simp only [ls, List.length_map]; nlinarith
    · simp [p0_def, ls, List.map_map, Function.comp_def, scaleAMod]

private lemma metrDiaAx_image_scale {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (f : ADiaMod {r} → ADiaMod {s}) (hf_univ : f .univ = .univ) (hf_cl : f .closure = .closure)
    (hf_dist : ∀ t, f (.dist t) = .dist ⟨s, rfl⟩) :
    (MetrDiaAx {r}).image (PolyFormula.mapMod f) ⊆ MetrDiaAx {s} := by
  rintro _ ⟨ψ, hψ, rfl⟩; rw [metrDiaAx_def] at hψ ⊢
  simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hψ ⊢
  rcases hψ with (⟨χ, hχ, rfl⟩ | (rfl | rfl | rfl)) | ⟨t, rfl⟩
  · refine .inl (.inl ⟨χ.mapMod (scaleAMod r s),
      metrAx_singleton_image_scaleAMod hr hs ⟨χ, hχ, rfl⟩, ?_⟩)
    rw [PolyFormula.mapMod_comp, PolyFormula.mapMod_comp]
    congr 1; funext j; cases j <;> simp [scaleAMod, hf_univ, hf_dist]
  · exact .inl (.inr (.inl (by simp [p0_def, hf_cl])))
  · exact .inl (.inr (.inr (.inl (by simp [p0_def, hf_cl]))))
  · exact .inl (.inr (.inr (.inr (by simp [p0_def, hf_cl, hf_univ]))))
  · exact .inr ⟨⟨s, rfl⟩, by simp [p0_def, hf_cl, hf_dist]⟩

/-- Syntactic equivalence between $\mathrm{Metr}(\{r\}, \Diamond) + \mathrm{Con}_\Diamond$ and
$\mathrm{S4UC}_{<1}$ for any positive parameter $r > 0$. -/
theorem mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic {r : ℝ} (hr : 0 < r)
    (φ : PolyFormula (ADiaMod {r}) ℕ) :
    φ ∈ logicAdd (MetrDiaLogic {r}) (ADiaCon {r} .closure) ↔
      φ.mapMod (rescaleADiaMod r) ∈ S4UC1Logic := by
  rw [s4uc1Logic_eq_logicAdd, metrDiaLogic_def, metrDiaLogic_def, ADiaCon_closure, ADiaCon_closure,
    logicAdd_normalLogicGen_eq, logicAdd_normalLogicGen_eq, mem_normalLogicGen_iff,
    mem_normalLogicGen_iff]
  constructor
  · refine derives_mapMod ?_
    rintro _ ⟨ψ, hψ | hψ, rfl⟩
    · exact Set.mem_union_left _
        (metrDiaAx_image_scale hr one_pos (rescaleADiaMod r) rfl rfl (fun _ ↦ rfl) ⟨ψ, hψ, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hψ]; exact Set.mem_union_right _ (by simp [conTop_def, p0_def])
  · intro hder; rw [← mapMod_unscale_rescale r φ]
    refine derives_mapMod ?_ hder
    rintro _ ⟨ψ, hψ | hψ, rfl⟩
    · exact Set.mem_union_left _
        (metrDiaAx_image_scale one_pos hr (unscaleADiaMod r) rfl rfl (fun _ ↦ rfl) ⟨ψ, hψ, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hψ]
      exact Set.mem_union_right _ (by simp [conTop_def, p0_def, unscaleADiaMod])

@[instance_reducible]
private noncomputable def scaledMetricSpace (X : Type*) [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    MetricSpace X :=
  let d : X → X → ℝ := fun x y ↦ c * dist x y
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by simp [d, dist_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp only [d]; linarith [mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le]
  have hd_eq : ∀ {x y}, d x y = 0 → x = y := fun h ↦
    eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left hc.ne')
  { dist := d, dist_self := hd_self, dist_comm := hd_comm, dist_triangle := hd_tri
    edist := fun x y ↦ ENNReal.ofReal (d x y), edist_dist := fun _ _ ↦ rfl
    toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri, uniformity_dist := rfl
    toBornology := Bornology.ofDist d hd_comm hd_tri, cobounded_sets := rfl
    eq_of_dist_eq_zero := @hd_eq }

private lemma scaledMetricSpace_topologicalSpace_eq (X : Type*) [inst : MetricSpace X]
    {c : ℝ} (hc : 0 < c) :
    (scaledMetricSpace X c hc).toUniformSpace.toTopologicalSpace =
      inst.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [@Metric.isOpen_iff X (scaledMetricSpace X c hc).toPseudoMetricSpace,
    @Metric.isOpen_iff X inst.toPseudoMetricSpace]
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨ε, hε, hball⟩ ↦ ⟨ε / c, div_pos hε hc, fun y hy ↦ ?_⟩,
    fun ⟨δ, hδ, hball⟩ ↦ ⟨c * δ, mul_pos hc hδ, fun y hy ↦ ?_⟩⟩
  · refine hball ?_; change c * @dist X inst.toDist y x < ε; rwa [mul_comm, ← lt_div_iff₀ hc]
  · refine hball ?_; change c * @dist X inst.toDist y x < c * δ at hy
    exact (mul_lt_mul_iff_right₀ hc).mp hy

private lemma topMetricSatisfies_scale_iff (X : Type*) [inst : MetricSpace X]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (f : ADiaMod {r} → ADiaMod {s})
    (hf_univ : f .univ = .univ) (hf_cl : f .closure = .closure)
    (hf_dist : ∀ t, f (.dist t) = .dist ⟨s, rfl⟩)
    (V : ℕ → Set X) (w : X) (φ : PolyFormula (ADiaMod {r}) ℕ) :
    @TopMetricSatisfies ℕ X (scaledMetricSpace X (s / r) (div_pos hs hr)) {s}
      V w (φ.mapMod f) ↔
      @TopMetricSatisfies ℕ X inst {r} V w φ := by
  have htop := scaledMetricSpace_topologicalSpace_eq X (div_pos hs hr)
  have hcl : ∀ S : Set X,
      @closure X (scaledMetricSpace X (s / r) (div_pos hs hr)).toUniformSpace.toTopologicalSpace S =
        @closure X inst.toUniformSpace.toTopologicalSpace S := fun S ↦ by rw [htop]
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp ψ χ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | dia i ψ ih =>
    cases i with
    | univ =>
      simp only [PolyFormula.mapMod_dia, hf_univ, topMetricSatisfies_dia_univ]
      exact exists_congr ih
    | closure =>
      simp only [PolyFormula.mapMod_dia, hf_cl, topMetricSatisfies_dia_closure]
      have hset : {v : X | @TopMetricSatisfies ℕ X (scaledMetricSpace X (s / r) (div_pos hs hr))
          {s} V v (ψ.mapMod f)} = {v : X | @TopMetricSatisfies ℕ X inst {r} V v ψ} := Set.ext ih
      rw [hset, hcl]
    | dist t =>
      simp only [PolyFormula.mapMod_dia, hf_dist, topMetricSatisfies_dia_dist,
        Set.mem_singleton_iff.mp t.property]
      refine exists_congr fun v ↦ and_congr ?_ (ih v)
      change (s / r) * @dist X inst.toDist w v < s ↔ @dist X inst.toDist w v < r
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr, mul_lt_mul_iff_right₀ hs]

/-- Positive-singleton rescaling completeness for connected compact metric spaces: for any $r > 0$,
the $(\{r\}, \Diamond)$-logic of all connected compact metric spaces in `Type u` is
$\mathrm{Metr}(\{r\}, \Diamond) + \mathrm{Con}_\Diamond$. -/
theorem s4uc1_connected_compact_metric_completeness_pos.{u} {r : ℝ} (hr : 0 < r)
    (φ : PolyFormula (ADiaMod {r}) ℕ) :
    (∀ (X : Type u) [MetricSpace X] [ConnectedSpace X] [CompactSpace X],
      TopMetricValidOnSpace X {r} φ) ↔
      φ ∈ logicAdd (MetrDiaLogic {r}) (ADiaCon {r} .closure) := by
  rw [mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic hr,
    ← s4uc1_connected_compact_metric_completeness.{u}]
  constructor
  · intro hvalid X instM hconn hcomp V w
    have htop := @scaledMetricSpace_topologicalSpace_eq X instM (r / 1) (div_pos hr one_pos)
    have hconn_s : @ConnectedSpace X
        (@scaledMetricSpace X instM (r / 1)
          (div_pos hr one_pos)).toUniformSpace.toTopologicalSpace := by rw [htop]; exact hconn
    have hcomp_s : @CompactSpace X
        (@scaledMetricSpace X instM (r / 1)
          (div_pos hr one_pos)).toUniformSpace.toTopologicalSpace := by rw [htop]; exact hcomp
    have hiff := @topMetricSatisfies_scale_iff X instM 1 r one_pos hr (unscaleADiaMod r) rfl rfl
      (fun _ ↦ rfl) V w (φ.mapMod (rescaleADiaMod r))
    rw [mapMod_unscale_rescale] at hiff
    exact hiff.mp
      (@hvalid X (@scaledMetricSpace X instM (r / 1) (div_pos hr one_pos)) hconn_s hcomp_s V w)
  · intro hvalid X instM hconn hcomp V w
    have htop := @scaledMetricSpace_topologicalSpace_eq X instM (1 / r) (div_pos one_pos hr)
    have hconn_s : @ConnectedSpace X
        (@scaledMetricSpace X instM (1 / r)
          (div_pos one_pos hr)).toUniformSpace.toTopologicalSpace := by rw [htop]; exact hconn
    have hcomp_s : @CompactSpace X
        (@scaledMetricSpace X instM (1 / r)
          (div_pos one_pos hr)).toUniformSpace.toTopologicalSpace := by rw [htop]; exact hcomp
    exact (@topMetricSatisfies_scale_iff X instM r 1 hr one_pos (rescaleADiaMod r) rfl rfl
      (fun _ ↦ rfl) V w φ).mp
      (@hvalid X (@scaledMetricSpace X instM (1 / r) (div_pos one_pos hr)) hconn_s hcomp_s V w)

/-- Positive-singleton rescaling completeness for connected metric spaces: for any $r > 0$, the
$(\{r\}, \Diamond)$-logic of all connected metric spaces in `Type u` is
$\mathrm{Metr}(\{r\}, \Diamond) + \mathrm{Con}_\Diamond$. -/
theorem s4uc1_connected_metric_completeness_pos.{u} {r : ℝ} (hr : 0 < r)
    (φ : PolyFormula (ADiaMod {r}) ℕ) :
    (∀ (X : Type u) [MetricSpace X] [ConnectedSpace X],
      TopMetricValidOnSpace X {r} φ) ↔
      φ ∈ logicAdd (MetrDiaLogic {r}) (ADiaCon {r} .closure) := by
  refine ⟨fun hvalid ↦ (s4uc1_connected_compact_metric_completeness_pos.{u} hr φ).mp
    fun X _ _ _ ↦ hvalid X, fun hφ X instM hconn V w ↦ ?_⟩
  rw [mem_metrDiaLogic_singleton_add_con_iff_s4uc1Logic hr] at hφ
  have htop := @scaledMetricSpace_topologicalSpace_eq X instM (1 / r) (div_pos one_pos hr)
  have hconn_s : @ConnectedSpace X
      (@scaledMetricSpace X instM (1 / r)
        (div_pos one_pos hr)).toUniformSpace.toTopologicalSpace := by rw [htop]; exact hconn
  exact (@topMetricSatisfies_scale_iff X instM r 1 hr one_pos (rescaleADiaMod r) rfl rfl
    (fun _ ↦ rfl) V w φ).mp (@s4uc1Logic_sound_connectedMetricSpace _ hφ X
    (@scaledMetricSpace X instM (1 / r) (div_pos one_pos hr)) hconn_s V w)

end TopologicalConnectedCompleteness

/-! ### Separation and Consistency -/

section SeparationAndConsistency

/-- The graph-connectedness axiom $\mathrm{Con}_1$ is not derivable in $\mathrm{Metr}(\{1\})$,
witnessed by the concrete 2-point metric space $\{0, 2\} \subseteq \mathbb{R}$ at distance $2$. -/
theorem aCon_not_mem_metrLogic :
    ACon {(1 : ℝ)} ⟨1, rfl⟩ ∉ MetrLogic {(1 : ℝ)} := by
  intro hmem
  let X := ({(0 : ℝ), 2} : Set ℝ)
  let x₀ : X := ⟨0, .inl rfl⟩; let x₂ : X := ⟨2, .inr rfl⟩
  have hpos1 : ∀ r ∈ ({(1 : ℝ)} : Set ℝ), 0 < r := fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr]; exact one_pos
  have hsat := metrLogic_sound_metricSpace hpos1 hmem X (fun _ ↦ {x₀}) x₀
  simp only [ACon_def, conSymm_def, p0_def, satisfies_imp, satisfies_and, satisfies_dia,
    satisfies_var, satisfies_neg, metricAFrame_univ, metricAFrame_dist, metricRel_iff, true_and,
    Set.mem_singleton_iff] at hsat
  have hx₂_ne : x₂ ≠ x₀ := fun h ↦ by
    have hv : (2 : ℝ) = 0 := congrArg Subtype.val h; norm_num at hv
  obtain ⟨z, rfl, t, hdist, ht_ne⟩ := hsat ⟨⟨x₀, rfl⟩, ⟨x₂, hx₂_ne⟩⟩
  rcases t.property with ht0 | ht2
  · exact ht_ne (Subtype.ext ht0)
  · rw [Subtype.dist_eq, Real.dist_eq, show x₀.val = 0 from rfl, ht2] at hdist; norm_num at hdist

/-- $\mathrm{Metr}(\{1\}) + \mathrm{Con}_1$ is a strictly stronger extension of
$\mathrm{Metr}(\{1\})$. -/
theorem metrLogic_ssubset_metrLogic_add_con :
    MetrLogic {(1 : ℝ)} ⊂ logicAdd (MetrLogic {(1 : ℝ)}) (ACon {(1 : ℝ)} ⟨1, rfl⟩) :=
  ⟨subset_logicAdd _ _, fun hsub ↦ aCon_not_mem_metrLogic (hsub (mem_logicAdd_self _ _))⟩

/-- Consistency of $\mathrm{Metr}(A) + \mathrm{Con}_a$ for any set $A$ of positive real numbers and
$a \in A$, witnessed by the concrete 2-point $a$-connected metric space $\{0, a/2\} \subseteq
\mathbb{R}$. -/
theorem consistent_metrLogic_add_con {A : Set ℝ} (hA : ∀ r ∈ A, 0 < r) (a : A) :
    (.bot : PolyFormula (AMod A) ℕ) ∉ logicAdd (MetrLogic A) (ACon A a) := by
  intro hbot
  have ha : 0 < a.val := hA a.val a.property
  let X := ({(0 : ℝ), a.val / 2} : Set ℝ)
  have hconn : MetricAConnected X a.val := by
    rw [metricAConnected_iff, frameConnected_iff]; intro u v
    refine .single (.inl ?_); rw [metricRel_iff, Subtype.dist_eq, Real.dist_eq]
    rcases u.property with hu | hu <;> rcases v.property with hv | hv <;>
      rw [hu, hv, abs_lt] <;> constructor <;> linarith
  exact metrLogic_add_con_sound hA a hbot X hconn (fun _ ↦ ∅) ⟨0, .inl rfl⟩

/-- The topological connectedness axiom $\mathrm{Con}_\Diamond$ is not derivable in
$\mathrm{Metr}(\{1\}, \Diamond)$, witnessed by the disconnected 2-point metric space
$\{0, 2\} \subseteq \mathbb{R}$. -/
theorem conTop_not_mem_metrDiaLogic :
    (conTop .univ .closure : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) ∉ MetrDiaLogic {(1 : ℝ)} := by
  intro hmem
  let X := ({(0 : ℝ), 2} : Set ℝ)
  let x₀ : X := ⟨0, .inl rfl⟩; let x₂ : X := ⟨2, .inr rfl⟩
  have hpos1 : ∀ r ∈ ({(1 : ℝ)} : Set ℝ), 0 < r := fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr]; exact one_pos
  have hsat := metrDiaLogic_sound_topMetricSpace hpos1 hmem X (fun _ ↦ {x₀}) x₀
  simp only [conTop_def, p0_def, topMetricSatisfies_imp, topMetricSatisfies_and,
    topMetricSatisfies_dia_univ, topMetricSatisfies_dia_closure, topMetricSatisfies_var,
    topMetricSatisfies_neg, Set.mem_singleton_iff] at hsat
  have hx₂_ne : x₂ ≠ x₀ := fun h ↦ by
    have hv : (2 : ℝ) = 0 := congrArg Subtype.val h; norm_num at hv
  obtain ⟨z, hz1, hz2⟩ := hsat ⟨⟨x₀, rfl⟩, ⟨x₂, hx₂_ne⟩⟩
  have hset2 : {v : X | v ≠ x₀} = {x₂} := by
    ext v; refine ⟨fun hne ↦ ?_, fun hv ↦ (Set.mem_singleton_iff.mp hv) ▸ hx₂_ne⟩
    rcases v.property with hv0 | hv2
    · exact False.elim (hne (Subtype.ext hv0))
    · exact Set.mem_singleton_iff.mpr (Subtype.ext hv2)
  rw [show {v : X | v = x₀} = {x₀} from rfl, isClosed_singleton.closure_eq,
    Set.mem_singleton_iff] at hz1
  rw [hset2, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hz2
  exact hx₂_ne (hz2.symm.trans hz1)

/-- $\mathrm{S4UC}_{<1}$ is a strictly stronger extension of $\mathrm{Metr}(\{1\}, \Diamond)$. -/
theorem metrDiaLogic_ssubset_s4uc1Logic :
    MetrDiaLogic {(1 : ℝ)} ⊂ S4UC1Logic := by
  rw [s4uc1Logic_eq_logicAdd]
  exact ⟨subset_logicAdd _ _, fun hsub ↦ conTop_not_mem_metrDiaLogic (hsub (mem_logicAdd_self _ _))⟩

/-- Consistency of $\mathrm{S4UC}_{<1}$, witnessed by the connected compact metric space
$[0, 2] \subseteq \mathbb{R}$. -/
theorem consistent_s4uc1Logic :
    (.bot : PolyFormula (ADiaMod {(1 : ℝ)}) ℕ) ∉ S4UC1Logic := by
  intro hbot
  let X := Set.Icc (0 : ℝ) 2
  have : ConnectedSpace X := isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (s4uc1_connected_compact_metric_completeness.{0} .bot).mpr hbot X
    (fun _ ↦ ∅) ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

/-- Nontriviality of the distance modality $\Diamond_1$ in $\mathrm{S4UC}_{<1}$: the collapse
formula $\Diamond_1 p_0 \to p_0$ does not belong to $\mathrm{S4UC}_{<1}$, witnessed on the
connected compact metric space $[0, 2] \subseteq \mathbb{R}$. -/
theorem dia_dist_imp_not_mem_s4uc1Logic :
    (PolyFormula.imp (.dia (.dist ⟨1, rfl⟩) p0) p0) ∉ S4UC1Logic := by
  intro hmem
  let X := Set.Icc (0 : ℝ) 2
  have : ConnectedSpace X := isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let w : X := ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  let v : X := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hsat := (s4uc1_connected_compact_metric_completeness.{0} _).mpr hmem X (fun _ ↦ {v}) w
  simp only [p0_def, topMetricSatisfies_imp, topMetricSatisfies_dia_dist, topMetricSatisfies_var,
    Set.mem_singleton_iff] at hsat
  have hwv : dist w v < 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |(0 : ℝ) - 1 / 2| < 1; norm_num
  have hval : (0 : ℝ) = 1 / 2 := congrArg Subtype.val (hsat ⟨v, hwv, rfl⟩)
  norm_num at hval

end SeparationAndConsistency

end MetricModalLogic
