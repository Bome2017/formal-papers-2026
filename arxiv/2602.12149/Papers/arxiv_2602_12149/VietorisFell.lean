module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ateş, F. Mynard, S. Sağıroğlu, "On
   some convergence approach structures on hyperspaces", arXiv:2602.12149,
   https://arxiv.org/abs/2602.12149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12149.CocompactFell

/-!
# Vietoris Convergence Approach Structures, Counterexamples, and Fell Structures

This module formalizes the remaining results of Section 4 (`Cocompact and Fell`, lines 1399–1656)
of Ateş, Mynard, and Sağıroğlu, *On some convergence approach structures on hyperspaces*
(`arXiv:2602.12149v1`) under standard Lean axioms, building on `CocompactFell.lean`:

1. `lowerRegularInf`, `lowerRegularSup`, `vietorisWedgeFrame`, `vietorisVeeFrame`, `lambdaUV`,
   `lambdaLV`, `lambdaUVSpace`, `lambdaLVSpace`: the lower regular function frame
   $\mathcal{L} = \mathscr{C}(X, [0, \infty])$, its lifts $\mu^\wedge, \mu^\vee$, generated
   frames $\mathcal{L}^\wedge, \mathcal{L}^\vee$, and Vietoris $\wedge$- and $\vee$-approach
   structures $\lambda_{uV}, \lambda_{lV}$ with both frame-adherence and contraction formulas.
2. `lambdaLV_le_lowerKuratowski`, `lambdaLV_eq_lowerKuratowski` (Theorem `thm:lKfinerthanlV`):
   $\lambda_{lK} \ge \lambda_{lV}$ over convergence approach spaces, with equality over approach
   spaces.
3. `threePoint_lowerKuratowski_ne_lowerVietoris` (Example $\lim_{lK} \neq \lim_{lV}$): the
   3-point non-topological pretopology on `Fin 3` separating $\lim_{lK}$ from $\lim_{lV}$ and
   $\lambda_{lK}$ from $\lambda_{lV}$.
4. `discreteNat_lambdaUF_ne_lambdaUFFrame` (Example $\lambda_{uF} \neq \lambda_{\mathcal{L}_{uF}}$):
   the discrete approach space on `ℕ` separating $\lambda_{uF}$ from $\lambda_{\mathcal{L}_{uF}}$.
5. `lambdaFBar`, `lambdaF`, `lambdaFBarSpace`, `lambdaFSpace`, `lambdaF_le_lambdaFBar`,
   `lambdaFBar_le_kuratowski`, and `hyperspaceNetApproach`: the Fell convergence approach
   structures $\lambda_{\bar{F}}$ and $\lambda_F$, ordering
   $\lambda_K \ge \lambda_{\bar{F}} \ge \lambda_F$, and net convergence on hyperspaces.
-/

public section

namespace Papers.arxiv_2602_12149

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal Topology

section VietorisApproach

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Lower-regular infimum lift $\mu^\wedge(A) = \bigwedge_{x \in A} \mu(x)$ of a function
$\mu : X \to [0, \infty]$ to `ClosedSubsets L`. -/
@[expose] noncomputable def lowerRegularInf {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (A : ClosedSubsets L) : ℝ≥0∞ :=
  ⨅ x ∈ (A : Set X), μ x

omit [PreconvergenceApproachSpace X] in
/-- Definitional unfolding of `lowerRegularInf`. -/
lemma lowerRegularInf_def {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (A : ClosedSubsets L) :
    lowerRegularInf μ A = ⨅ x ∈ (A : Set X), μ x :=
  rfl

/-- Lower-regular supremum lift $\mu^\vee(A) = \bigvee_{x \in A} \mu(x)$ of a function
$\mu : X \to [0, \infty]$ to `ClosedSubsets L`. -/
@[expose] noncomputable def lowerRegularSup {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (A : ClosedSubsets L) : ℝ≥0∞ :=
  ⨆ x ∈ (A : Set X), μ x

omit [PreconvergenceApproachSpace X] in
/-- Definitional unfolding of `lowerRegularSup`. -/
lemma lowerRegularSup_def {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (A : ClosedSubsets L) :
    lowerRegularSup μ A = ⨆ x ∈ (A : Set X), μ x :=
  rfl

variable (X) in
/-- Lower regular function frame $\mathcal{L}^\wedge = \{\sup_{\mu \in J} \mu^\wedge : J \subseteq
\mathcal{L}\}$ generating the Vietoris $\wedge$-approach structure on $\mathcal{C}_{c(\lambda)}$. -/
@[expose] def vietorisWedgeFrame : Set (ClosedSubsets (coreflection X) → ℝ≥0∞) :=
  {g | ∃ J : Set (Contraction X ℝ≥0∞), g = fun A ↦ ⨆ μ ∈ J, lowerRegularInf μ A}

/-- Definitional unfolding of `vietorisWedgeFrame`. -/
lemma vietorisWedgeFrame_def :
    vietorisWedgeFrame X =
      {g | ∃ J : Set (Contraction X ℝ≥0∞), g = fun A ↦ ⨆ μ ∈ J, lowerRegularInf μ A} :=
  rfl

/-- Every generator $\mu^\wedge$ ($\mu \in \mathcal{L}$) belongs to `vietorisWedgeFrame X`. -/
lemma lowerRegularInf_mem_vietorisWedgeFrame (μ : Contraction X ℝ≥0∞) :
    lowerRegularInf (L := coreflection X) μ ∈ vietorisWedgeFrame X := by
  refine ⟨({μ} : Set (Contraction X ℝ≥0∞)), funext fun C ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_iSup₂_of_le (α := ℝ≥0∞) μ (Set.mem_singleton μ) le_rfl
  · refine iSup₂_le (α := ℝ≥0∞) fun ν hν ↦ ?_
    rw [Set.mem_singleton_iff.mp hν]

variable (X) in
/-- Lower regular function frame
$\mathcal{L}^\vee = \{\sup_{j \in J} \inf_{k \in K_j} \mu_{j,k}^\vee : K_j\text{ finite},\
\mu_{j,k} \in \mathcal{L}\}$ generating the Vietoris $\vee$-approach structure on
$\mathcal{C}_{c(\lambda)}$. -/
@[expose] def vietorisVeeFrame : Set (ClosedSubsets (coreflection X) → ℝ≥0∞) :=
  {g | ∃ S : Set (Finset (Contraction X ℝ≥0∞)),
    g = fun A ↦ ⨆ K ∈ S, ⨅ μ ∈ K, lowerRegularSup μ A}

/-- Definitional unfolding of `vietorisVeeFrame`. -/
lemma vietorisVeeFrame_def :
    vietorisVeeFrame X =
      {g | ∃ S : Set (Finset (Contraction X ℝ≥0∞)),
        g = fun A ↦ ⨆ K ∈ S, ⨅ μ ∈ K, lowerRegularSup μ A} :=
  rfl

/-- Every generator $\mu^\vee$ ($\mu \in \mathcal{L}$) belongs to `vietorisVeeFrame X`. -/
lemma lowerRegularSup_mem_vietorisVeeFrame (μ : Contraction X ℝ≥0∞) :
    lowerRegularSup (L := coreflection X) μ ∈ vietorisVeeFrame X := by
  refine ⟨({({μ} : Finset (Contraction X ℝ≥0∞))} : Set (Finset (Contraction X ℝ≥0∞))),
    funext fun C ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_iSup₂_of_le (α := ℝ≥0∞) ({μ} : Finset (Contraction X ℝ≥0∞)) (Set.mem_singleton _)
      (le_iInf₂ fun ν hν ↦ by rw [Finset.mem_singleton.mp hν])
  · refine iSup₂_le (α := ℝ≥0∞) fun K hK ↦ ?_
    rw [Set.mem_singleton_iff.mp hK]
    exact iInf₂_le (α := ℝ≥0∞) μ (Finset.mem_singleton_self μ)

/-- Vietoris $\wedge$-approach limit operator $\lambda_{uV}\mathfrak{F}(A)$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[expose] noncomputable def lambdaUV
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ vietorisWedgeFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A

/-- Definitional unfolding of `lambdaUV`. -/
lemma lambdaUV_def
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaUV FF A =
      ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ vietorisWedgeFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A :=
  rfl

/-- Vietoris $\vee$-approach limit operator $\lambda_{lV}\mathfrak{F}(A)$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[expose] noncomputable def lambdaLV
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ vietorisVeeFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A

/-- Definitional unfolding of `lambdaLV`. -/
lemma lambdaLV_def
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaLV FF A =
      ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ vietorisVeeFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A :=
  rfl

omit [PreconvergenceApproachSpace X] in
private lemma lowerRegularInf_tsub_const {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) {γ : ℝ≥0∞} (hγ : γ < ⊤) (A : ClosedSubsets L) :
    lowerRegularInf (fun x ↦ μ x - γ) A = lowerRegularInf μ A - γ := by
  rw [lowerRegularInf_def, lowerRegularInf_def]
  by_cases hA : (A : Set X).Nonempty
  · exact iInf_tsub_const_of_nonempty hA μ γ
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    simp [hA, ENNReal.top_sub hγ.ne]

omit [PreconvergenceApproachSpace X] in
private lemma lowerRegularSup_tsub_const {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (γ : ℝ≥0∞) (A : ClosedSubsets L) :
    lowerRegularSup (fun x ↦ μ x - γ) A = lowerRegularSup μ A - γ := by
  rw [lowerRegularSup_def, lowerRegularSup_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le (α := ℝ≥0∞) fun x hx ↦
      tsub_le_tsub_right (le_iSup₂_of_le (f := fun y (_ : y ∈ (A : Set X)) ↦ μ y) x hx le_rfl) γ
  · rw [tsub_le_iff_right]
    refine iSup₂_le (α := ℝ≥0∞) fun x hx ↦ ?_
    have h1 : μ x - γ ≤ ⨆ y ∈ (A : Set X), μ y - γ :=
      le_iSup₂_of_le (f := fun y (_ : y ∈ (A : Set X)) ↦ μ y - γ) x hx le_rfl
    exact tsub_le_iff_right.mp h1

/-- Contraction-supremum formula for `lambdaUV`:
$\lambda_{uV}\mathfrak{F}(A) = \bigvee_{\mu \in \mathcal{L}}
\left(\mu^\wedge(A) \ominus \bigvee_{\mathcal{F} \in \mathfrak{F}}
\bigwedge_{C \in \mathcal{F}} \mu^\wedge(C)\right)$. -/
theorem lambdaUV_eq_iSup_contraction
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaUV FF A =
      ⨆ μ : Contraction X ℝ≥0∞,
        (lowerRegularInf μ A - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularInf μ C) := by
  rw [lambdaUV_def]
  refine frameApproach_eq_iSup_iInf_generators
    (fun μ : Contraction X ℝ≥0∞ ↦ lowerRegularInf (L := coreflection X) μ)
    (fun μ γ hγ ↦ ⟨⟨fun x ↦ μ x - γ, isContraction_tsub_const μ.isContraction γ⟩,
      funext fun C ↦ lowerRegularInf_tsub_const μ hγ C⟩)
    (vietorisWedgeFrame X) lowerRegularInf_mem_vietorisWedgeFrame ?_ FF A
  rintro g ⟨J, rfl⟩
  refine ⟨(fun μ ↦ ({μ} : Finset (Contraction X ℝ≥0∞))) '' J, funext fun C ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · refine iSup₂_le (α := ℝ≥0∞) fun μ hμ ↦ ?_
    exact le_iSup₂_of_le (α := ℝ≥0∞) ({μ} : Finset (Contraction X ℝ≥0∞)) ⟨μ, hμ, rfl⟩
      (le_iInf₂ fun ν hν ↦ by rw [Finset.mem_singleton.mp hν])
  · refine iSup₂_le (α := ℝ≥0∞) fun K hK ↦ ?_
    rcases hK with ⟨μ, hμ, rfl⟩
    exact (iInf₂_le (α := ℝ≥0∞) μ (Finset.mem_singleton_self μ)).trans
      (le_iSup₂_of_le (α := ℝ≥0∞) μ hμ le_rfl)

/-- Contraction-supremum formula for `lambdaLV`:
$\lambda_{lV}\mathfrak{F}(A) = \bigvee_{\mu \in \mathcal{L}}
\left(\mu^\vee(A) \ominus \bigvee_{\mathcal{F} \in \mathfrak{F}}
\bigwedge_{C \in \mathcal{F}} \mu^\vee(C)\right)$. -/
theorem lambdaLV_eq_iSup_contraction
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaLV FF A =
      ⨆ μ : Contraction X ℝ≥0∞,
        (lowerRegularSup μ A - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C) := by
  rw [lambdaLV_def]
  refine frameApproach_eq_iSup_iInf_generators
    (fun μ : Contraction X ℝ≥0∞ ↦ lowerRegularSup (L := coreflection X) μ)
    (fun μ γ _ ↦ ⟨⟨fun x ↦ μ x - γ, isContraction_tsub_const μ.isContraction γ⟩,
      funext fun C ↦ lowerRegularSup_tsub_const μ γ C⟩)
    (vietorisVeeFrame X) lowerRegularSup_mem_vietorisVeeFrame
    (fun _ ⟨S, hS⟩ ↦ ⟨S, hS⟩) FF A

/-- Pointwise contraction-supremum formula for `lambdaLV`:
$\lambda_{lV}\mathfrak{F}(A) = \bigvee_{x \in A} \bigvee_{\mu \in \mathcal{L}}
\left(\mu(x) \ominus \bigvee_{\mathcal{F} \in \mathfrak{F}}
\bigwedge_{C \in \mathcal{F}} \mu^\vee(C)\right)$. -/
theorem lambdaLV_eq_iSup_mem
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaLV FF A =
      ⨆ x ∈ (A : Set X), ⨆ μ : Contraction X ℝ≥0∞,
        (μ x - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C) := by
  rw [lambdaLV_eq_iSup_contraction]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun μ ↦ ?_
    set c : ℝ≥0∞ := ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C
    rw [lowerRegularSup_def, tsub_le_iff_right]
    refine iSup₂_le fun x hx ↦ ?_
    have h1 : μ x - c ≤ ⨆ y ∈ (A : Set X), ⨆ ν : Contraction X ℝ≥0∞,
        (ν y - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup ν C) :=
      le_iSup₂_of_le (f := fun y (_ : y ∈ (A : Set X)) ↦
        ⨆ ν : Contraction X ℝ≥0∞, (ν y - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup ν C))
        x hx (le_iSup_of_le μ le_rfl)
    exact tsub_le_iff_right.mp h1
  · refine iSup₂_le fun x hx ↦ iSup_le fun μ ↦ ?_
    refine le_trans ?_ (le_iSup (fun ν : Contraction X ℝ≥0∞ ↦
      lowerRegularSup ν A - ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup ν C) μ)
    exact tsub_le_tsub_right
      (le_iSup₂_of_le (f := fun y (_ : y ∈ (A : Set X)) ↦ μ y) x hx le_rfl) _

variable (X) in
/-- Vietoris $\wedge$-approach structure $\lambda_{uV}$ on $\mathcal{C}_{c(\lambda)}$. -/
@[expose, instance_reducible]
noncomputable def lambdaUVSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaUV
  monotone_approach _ _ hFG A := by
    rw [lambdaUV_def, lambdaUV_def]
    exact iSup₂_le fun ℋ hℋ ↦
      le_iSup₂_of_le ℋ (Filter.grill_mono_filter hFG hℋ) le_rfl

/-- Evaluation of `approach` on `lambdaUVSpace X`. -/
@[simp]
lemma lambdaUVSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaUVSpace X) FF A = lambdaUV FF A :=
  rfl

variable (X) in
/-- Vietoris $\vee$-approach structure $\lambda_{lV}$ on $\mathcal{C}_{c(\lambda)}$. -/
@[expose, instance_reducible]
noncomputable def lambdaLVSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaLV
  monotone_approach _ _ hFG A := by
    rw [lambdaLV_def, lambdaLV_def]
    exact iSup₂_le fun ℋ hℋ ↦
      le_iSup₂_of_le ℋ (Filter.grill_mono_filter hFG hℋ) le_rfl

/-- Evaluation of `approach` on `lambdaLVSpace X`. -/
@[simp]
lemma lambdaLVSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaLVSpace X) FF A = lambdaLV FF A :=
  rfl

variable (X) in
/-- `lambdaUVSpace X` is an approach space on $\mathcal{C}_{c(\lambda)}$. -/
theorem isApproach_lambdaUVSpace :
    @IsApproach (ClosedSubsets (coreflection X)) (lambdaUVSpace X) := by
  have hEq : lambdaUVSpace X =
      @PreconvergenceApproachSpace.induced (Contraction X ℝ≥0∞)
        (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
        (fun μ A ↦ lowerRegularInf μ A) := by
    ext FF A
    rw [lambdaUVSpace_approach, lambdaUV_eq_iSup_contraction,
      PreconvergenceApproachSpace.induced_approach]
    exact iSup_congr fun μ ↦
      (ennrealApproach_map_eq_sub_iSup_iInf (lowerRegularInf μ) FF A).symm
  rw [hEq]
  exact @PreconvergenceApproachSpace.isApproach_induced (Contraction X ℝ≥0∞)
    (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
    (fun _ ↦ instIsApproachENNReal) (fun μ A ↦ lowerRegularInf μ A)

variable (X) in
/-- `lambdaLVSpace X` is an approach space on $\mathcal{C}_{c(\lambda)}$. -/
theorem isApproach_lambdaLVSpace :
    @IsApproach (ClosedSubsets (coreflection X)) (lambdaLVSpace X) := by
  have hEq : lambdaLVSpace X =
      @PreconvergenceApproachSpace.induced (Contraction X ℝ≥0∞)
        (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
        (fun μ A ↦ lowerRegularSup μ A) := by
    ext FF A
    rw [lambdaLVSpace_approach, lambdaLV_eq_iSup_contraction,
      PreconvergenceApproachSpace.induced_approach]
    exact iSup_congr fun μ ↦
      (ennrealApproach_map_eq_sub_iSup_iInf (lowerRegularSup μ) FF A).symm
  rw [hEq]
  exact @PreconvergenceApproachSpace.isApproach_induced (Contraction X ℝ≥0∞)
    (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
    (fun _ ↦ instIsApproachENNReal) (fun μ A ↦ lowerRegularSup μ A)

end VietorisApproach

section LowerKuratowskiVsVietoris

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Theorem `thm:lKfinerthanlV` (Part 1): for any preconvergence approach space $(X, \lambda)$,
the lower-Kuratowski convergence approach structure is finer than the lower-Vietoris
convergence approach structure ($\lambda_{lK} \ge \lambda_{lV}$). -/
theorem lambdaLV_le_lowerKuratowski
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaLV FF A ≤
      ⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x := by
  rw [lambdaLV_eq_iSup_mem]
  refine iSup₂_le fun x hxA ↦ iSup_le fun μ ↦ ?_
  set α : ℝ≥0∞ := adherence (closedReduction_grill FF) x
  set γ : ℝ≥0∞ := ⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C
  refine le_trans ?_ (le_iSup₂_of_le x hxA le_rfl)
  rw [tsub_le_iff_right]
  change μ x ≤ α + γ
  by_cases hα : α = ⊤
  · rw [hα, top_add]
    exact le_top
  by_cases hγ : γ = ⊤
  · rw [hγ, add_top]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : α < α + (ε : ℝ≥0∞) := ENNReal.lt_add_right hα (ENNReal.coe_pos.mpr hε).ne'
  have hex : ∃ G : Filter X, Set.Meshes G.sets (closedReduction_grill FF) ∧
      approach G x < α + (ε : ℝ≥0∞) := by
    by_contra hall
    push Not at hall
    rw [show α = adherence (closedReduction_grill FF) x from rfl, adherence_def] at hlt
    exact not_le_of_gt hlt (le_iInf₂ hall)
  rcases hex with ⟨G, hMesh, hGx⟩
  have hγG : (⨆ S ∈ G, ⨅ w ∈ S, μ w) ≤ γ := by
    refine iSup₂_le fun S hSG ↦ ?_
    have hSgrill : S ∈ Set.grill (closedReduction_grill FF) :=
      Set.mem_grill_iff.mpr fun (T : Set X) hT ↦ hMesh hSG T hT
    have hHit : hitSet (L := coreflection X) S ∈ FF :=
      (mem_grill_closedReduction_grill_iff FF S).mp hSgrill
    refine le_trans ?_ (le_iSup₂_of_le (hitSet (L := coreflection X) S) hHit le_rfl)
    refine le_iInf₂ fun C hCS ↦ ?_
    rcases mem_hitSet_iff.mp hCS with ⟨z, hzC, hzS⟩
    exact (iInf₂_le z hzS).trans (le_iSup₂_of_le z hzC le_rfl)
  have hContr : μ x - (⨆ S ∈ G, ⨅ w ∈ S, μ w) ≤ α + (ε : ℝ≥0∞) := by
    rw [← ennrealApproach_map_eq_sub_iSup_iInf]
    exact (μ.isContraction G x).trans hGx.le
  calc
    μ x ≤ (α + (ε : ℝ≥0∞)) + ⨆ S ∈ G, ⨅ w ∈ S, μ w := tsub_le_iff_right.mp hContr
    _ ≤ (α + (ε : ℝ≥0∞)) + γ := add_le_add_right hγG _
    _ = α + γ + (ε : ℝ≥0∞) := by ac_rfl

/-- Contraction characterization of principal adherence (Section 2, line 882): in any
preconvergence approach space $(X, \lambda)$, the principal adherence map
$y \mapsto \mathrm{adh}_\lambda U(y)$ into $([0, \infty], \lambda_V)$ is a contraction if and only
if $\mathrm{adh}_\lambda U(x) \le \mathrm{adh}_\lambda U^{(\varepsilon)}(x) + \varepsilon$ for
every $\varepsilon \in [0, \infty]$ and $x \in X$. -/
theorem isContraction_principalAdherence_iff (U : Set X) :
    IsContraction (fun y : X ↦ principalAdherence U y) ↔
      ∀ (ε : ℝ≥0∞) (x : X),
        principalAdherence U x ≤ principalAdherence (thickening U ε) x + ε := by
  refine ⟨fun hc ε x ↦ ?_, fun hdiag F x ↦ ?_⟩
  · by_cases hε : ε = ⊤
    · subst hε
      rw [add_top]
      exact le_top
    by_cases ha : principalAdherence (thickening U ε) x = ⊤
    · rw [ha, top_add]
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
    have hlt : principalAdherence (thickening U ε) x <
        principalAdherence (thickening U ε) x + (r : ℝ≥0∞) :=
      ENNReal.lt_add_right ha (ENNReal.coe_pos.mpr hr).ne'
    have hex : ∃ G : Filter X, thickening U ε ∈ G.grill ∧
        approach G x < principalAdherence (thickening U ε) x + (r : ℝ≥0∞) := by
      by_contra hall
      push Not at hall
      rw [principalAdherence_eq_iInf_mem_grill] at hall hlt
      exact not_le_of_gt hlt (le_iInf₂ hall)
    rcases hex with ⟨G, hG, hGx⟩
    let B : Set ℝ≥0∞ := (fun y : X ↦ principalAdherence U y) '' thickening U ε
    have hBG : B ∈ (Filter.map (fun y : X ↦ principalAdherence U y) G).grill := by
      rw [Filter.mem_grill_iff]
      intro T hT
      rcases hG ((fun y : X ↦ principalAdherence U y) ⁻¹' T) (Filter.mem_map.mp hT) with
        ⟨z, hzT, hzU⟩
      exact ⟨principalAdherence U z, hzT, z, hzU, rfl⟩
    have hsSup : sSup B ≤ ε := sSup_le fun _ ⟨_, hzU, hEq⟩ ↦ hEq ▸ hzU
    have hSub : principalAdherence U x - ε ≤ approach G x := by
      refine (tsub_le_tsub_left hsSup _).trans ?_
      refine (le_trans ?_ (hc G x))
      rw [ennreal_approach_eq]
      exact le_iSup₂_of_le B hBG le_rfl
    calc
      principalAdherence U x ≤ approach G x + ε := tsub_le_iff_right.mp hSub
      _ ≤ (principalAdherence (thickening U ε) x + (r : ℝ≥0∞)) + ε :=
        add_le_add_left hGx.le ε
      _ = principalAdherence (thickening U ε) x + ε + (r : ℝ≥0∞) := by ac_rfl
  · rw [ennrealApproach_map_eq_sub_iSup_iInf]
    set ε : ℝ≥0∞ := ⨆ s ∈ F, ⨅ z ∈ s, principalAdherence U z
    by_cases hle : principalAdherence U x ≤ ε
    · rw [tsub_eq_zero_of_le hle]
      exact bot_le
    · push Not at hle
      rw [tsub_le_iff_right]
      by_cases hF : approach F x = ⊤
      · rw [hF, top_add]
        exact le_top
      by_cases hε : ε = ⊤
      · rw [hε, add_top]
        exact le_top
      refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
      set δ : ℝ≥0∞ := ε + (r : ℝ≥0∞)
      have hlt : ε < δ := ENNReal.lt_add_right hε (ENNReal.coe_pos.mpr hr).ne'
      have hThick : thickening U δ ∈ F.grill := by
        rw [Filter.mem_grill_iff]
        intro s hs
        have hslt : (⨅ z ∈ s, principalAdherence U z) < δ :=
          lt_of_le_of_lt (le_iSup₂_of_le s hs le_rfl) hlt
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine not_le_of_gt hslt (le_iInf₂ fun z hzs ↦ ?_)
        by_contra hz
        push Not at hz
        have hmem : z ∈ s ∩ thickening U δ := ⟨hzs, le_of_lt hz⟩
        rw [hemp] at hmem
        exact hmem
      have hThickLe : principalAdherence (thickening U δ) x ≤ approach F x := by
        rw [principalAdherence_eq_iInf_mem_grill]
        exact iInf₂_le F hThick
      calc
        principalAdherence U x ≤ principalAdherence (thickening U δ) x + δ := hdiag δ x
        _ ≤ approach F x + (ε + (r : ℝ≥0∞)) := add_le_add_left hThickLe δ
        _ = approach F x + ε + (r : ℝ≥0∞) := (add_assoc _ _ _).symm

private lemma isContraction_principalAdherence [IsApproach X] (U : Set X) :
    IsContraction (fun y : X ↦ principalAdherence U y) :=
  (isContraction_principalAdherence_iff U).mpr fun ε x ↦ IsApproach.isAdherenceDiagonal U ε x

/-- Theorem `thm:lKfinerthanlV` (Part 2): if $(X, \lambda)$ is an approach space, then
$\lambda_{lK} = \lambda_{lV}$. -/
theorem lambdaLV_eq_lowerKuratowski [IsApproach X]
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaLV FF A =
      ⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x := by
  refine le_antisymm (lambdaLV_le_lowerKuratowski FF A) ?_
  refine iSup₂_le fun x hxA ↦ ?_
  by_cases hbot : FF = ⊥
  · subst hbot
    rw [adherence_def]
    have hMesh : Set.Meshes (pure x : Filter X).sets
        (closedReduction_grill (⊥ : Filter (ClosedSubsets (coreflection X)))) := by
      intro S _ U hU
      rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, _⟩
      rcases hH ∅ trivial with ⟨y, hy, _⟩
      exact False.elim hy
    exact (iInf₂_le (pure x : Filter X) hMesh).trans (by simp)
  · have hAdhLe : adherence (closedReduction_grill FF) x ≤
        ⨆ H ∈ FF.grill,
          principalAdherence (⋃₀ (((↑) : ClosedSubsets (coreflection X) → Set X) '' H)) x := by
      refine le_of_forall_gt_imp_ge_of_dense fun β hβ ↦ ?_
      have hex : ∀ H : Set (ClosedSubsets (coreflection X)), H ∈ FF.grill →
          ∃ G : Filter X,
            (⋃₀ (((↑) : ClosedSubsets (coreflection X) → Set X) '' H)) ∈ G.grill ∧
            approach G x < β := by
        intro H hH
        have hlt : principalAdherence
            (⋃₀ (((↑) : ClosedSubsets (coreflection X) → Set X) '' H)) x < β :=
          lt_of_le_of_lt (le_iSup₂_of_le H hH le_rfl) hβ
        by_contra hall
        push Not at hall
        rw [principalAdherence_eq_iInf_mem_grill] at hlt
        exact not_le_of_gt hlt (le_iInf₂ hall)
      choose G hGGrill hGlt using hex
      let D : Set (Filter X) := {F : Filter X | ∃ (H : Set _) (hH : H ∈ FF.grill), F = G H hH}
      have hMesh : Set.Meshes (sSup D).sets (closedReduction_grill FF) := by
        rw [Set.meshes_filter_iff]
        intro U hU
        rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
        exact Filter.grill_mono_filter (le_sSup (⟨H, hH, rfl⟩ : G H hH ∈ D)) (hGGrill H hH)
      rw [adherence_def]
      calc
        (⨅ (F : Filter X) (_ : Set.Meshes F.sets (closedReduction_grill FF)), approach F x) ≤
            approach (sSup D) x := iInf₂_le (sSup D) hMesh
        _ = ⨆ F ∈ D, approach F x := approach_sSup D x
        _ ≤ β := iSup₂_le fun F ⟨H, hH, hEq⟩ ↦ hEq ▸ (hGlt H hH).le
    refine hAdhLe.trans (iSup₂_le fun H hH ↦ ?_)
    let U : Set X := ⋃₀ (((↑) : ClosedSubsets (coreflection X) → Set X) '' H)
    let μ : Contraction X ℝ≥0∞ :=
      ⟨fun y ↦ principalAdherence U y, isContraction_principalAdherence U⟩
    have hμZero : (⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C) = 0 := by
      refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
      rcases hH s hs with ⟨C, hCs, hCH⟩
      refine (iInf₂_le C hCs).trans (iSup₂_le fun y hyC ↦ ?_)
      have hyU : y ∈ U := Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCH, rfl⟩, hyC⟩
      have hle : principalAdherence U y ≤ 0 := by
        simpa [hyU] using isCentered_iff_principalAdherence_le_indicator.mp inferInstance U y
      exact hle
    rw [lambdaLV_eq_iSup_mem]
    refine le_iSup₂_of_le x hxA (le_iSup_of_le μ ?_)
    change principalAdherence U x - (⨆ s ∈ FF, ⨅ C ∈ s, lowerRegularSup μ C) ≥
      principalAdherence U x
    rw [hμZero, tsub_zero]

end LowerKuratowskiVsVietoris

section ThreePointExample

variable {X : Type*}

/-- Neighborhood filter assignment $\mathcal{V}(a) = \{a\}^\uparrow$,
$\mathcal{V}(b) = \{a, b\}^\uparrow$, $\mathcal{V}(c) = \{b, c\}^\uparrow$ on
$\{a, b, c\} \cong \mathrm{Fin}\, 3$ (`0 = a`, `1 = b`, `2 = c`). -/
@[expose] def threePointNhds : Fin 3 → Filter (Fin 3)
  | ⟨0, _⟩ => pure 0
  | ⟨1, _⟩ => 𝓟 ({0, 1} : Set (Fin 3))
  | ⟨2, _⟩ => 𝓟 ({1, 2} : Set (Fin 3))

/-- Non-topological pretopological convergence operator on `Fin 3` induced by `threePointNhds`. -/
@[expose] def threePointLimit (F : Filter (Fin 3)) : Set (Fin 3) :=
  {x : Fin 3 | F ≤ threePointNhds x}

/-- `threePointLimit` is a pretopological convergence space on `Fin 3`. -/
theorem isPretopologicalSpace_threePointLimit :
    FilterConvergence.IsPretopologicalSpace threePointLimit := by
  refine ⟨⟨fun _ _ hFG _ hx ↦ hFG.trans hx, fun x ↦ ?_⟩, fun D x hx ↦ ?_⟩
  · match x with
    | ⟨0, _⟩ => simp [threePointLimit, threePointNhds]
    | ⟨1, _⟩ => simp [threePointLimit, threePointNhds]
    | ⟨2, _⟩ => simp [threePointLimit, threePointNhds]
  · rw [Set.mem_iInter₂] at hx
    exact sSup_le fun F hFD ↦ hx F hFD

/-- `threePointLimit` is not topological: $\{0\}$ is not closed because $1 \in \mathrm{adh}\{0\}$,
and $\{0, 1\}$ is not closed because $2 \in \mathrm{adh}\{0, 1\}$. -/
theorem not_isTopological_threePointLimit :
    ¬ FilterConvergence.IsClosed threePointLimit ({0} : Set (Fin 3)) ∧
      ¬ FilterConvergence.IsClosed threePointLimit ({0, 1} : Set (Fin 3)) := by
  refine ⟨fun h0 ↦ ?_, fun h01 ↦ ?_⟩
  · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := by
      refine h0 (F := threePointNhds 1) ?_ (le_rfl : threePointNhds 1 ≤ threePointNhds 1)
      rw [Filter.mem_grill_iff]
      intro S hS
      exact ⟨0, hS (by simp), rfl⟩
    simp at h1
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by
      refine h01 (F := threePointNhds 2) ?_ (le_rfl : threePointNhds 2 ≤ threePointNhds 2)
      rw [Filter.mem_grill_iff]
      intro S hS
      exact ⟨1, hS (by simp), by simp⟩
    simp at h2

/-- Lower-Vietoris limit operator for filters on the powerset $\mathcal{P}(X)$:
$A \in \lim_{lV}\mathfrak{F} \iff \forall O \subseteq X,\ O^c \in \mathcal{C}_L \land
(A \cap O).\mathrm{Nonempty} \implies \{S \subseteq X \mid (S \cap O).\mathrm{Nonempty}\}
\in \mathfrak{F}$. -/
@[expose] def lowerVietorisSetLimit (L : Filter X → Set X) (FF : Filter (Set X)) :
    Set (ClosedSubsets L) :=
  {A : ClosedSubsets L | ∀ O : Set X, FilterConvergence.IsClosed L Oᶜ →
    ((A : Set X) ∩ O).Nonempty → {S : Set X | (S ∩ O).Nonempty} ∈ FF}

/-- Lower-Kuratowski limit operator for filters on the powerset $\mathcal{P}(X)$:
$A \in \lim_{lK}\mathfrak{F} \iff A \subseteq \mathrm{adh}_L(\mathrm{rdc}(\mathfrak{F}^\#))$. -/
@[expose] def lowerKuratowskiSetLimit (L : Filter X → Set X) (FF : Filter (Set X)) :
    Set (ClosedSubsets L) :=
  {A : ClosedSubsets L | (A : Set X) ⊆ adherenceFamily L (Set.reduction FF.grill)}

/-- Quantitative lower-Vietoris distance for filters on $\mathcal{P}(X)$ in a preconvergence
approach space $(X, \lambda)$. -/
@[expose] noncomputable def lambdaLVSet [PreconvergenceApproachSpace X]
    (FF : Filter (Set X)) (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  ⨆ μ : Contraction X ℝ≥0∞,
    ((⨆ x ∈ (A : Set X), μ x) - ⨆ s ∈ FF, ⨅ S ∈ s, ⨆ x ∈ S, μ x)

/-- Quantitative lower-Kuratowski distance for filters on $\mathcal{P}(X)$ in a preconvergence
approach space $(X, \lambda)$. -/
@[expose] noncomputable def lambdaLKSet [PreconvergenceApproachSpace X]
    (FF : Filter (Set X)) (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  ⨆ x ∈ (A : Set X), adherence (Set.reduction FF.grill) x

private lemma closedSubsets_threePoint_eq_top_of_zero_mem
    (A : ClosedSubsets threePointLimit) (h0 : (0 : Fin 3) ∈ (A : Set (Fin 3))) :
    A = ⊤ := by
  have h1 : (1 : Fin 3) ∈ (A : Set (Fin 3)) := by
    refine A.2 (F := threePointNhds 1) ?_ (le_rfl : threePointNhds 1 ≤ threePointNhds 1)
    rw [Filter.mem_grill_iff]
    intro S hS
    exact ⟨0, hS (by simp), h0⟩
  have h2 : (2 : Fin 3) ∈ (A : Set (Fin 3)) := by
    refine A.2 (F := threePointNhds 2) ?_ (le_rfl : threePointNhds 2 ≤ threePointNhds 2)
    rw [Filter.mem_grill_iff]
    intro S hS
    exact ⟨1, hS (by simp), h1⟩
  refine ClosedSubsets.ext (Set.eq_univ_of_forall fun x ↦ ?_)
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma open_threePoint_zero_mem_of_nonempty {O : Set (Fin 3)}
    (hClosed : FilterConvergence.IsClosed threePointLimit Oᶜ) (hne : O.Nonempty) :
    (0 : Fin 3) ∈ O := by
  by_contra h0
  let B : ClosedSubsets threePointLimit := ⟨Oᶜ, hClosed⟩
  have hTop : B = ⊤ := closedSubsets_threePoint_eq_top_of_zero_mem B h0
  rcases hne with ⟨x, hx⟩
  have hxTop : x ∈ (B : Set (Fin 3)) := by
    rw [hTop]
    trivial
  exact hxTop hx

/-- Example (lines 1525–1543): for the 3-point pretopology `threePointLimit` on `Fin 3` and
$\mathfrak{F} = \{\{0\}\}^\uparrow$, every closed set belongs to $\lim_{lV}\mathfrak{F}$
($\lim_{lV}\mathfrak{F} = \top$), whereas $\lim_{lK}\mathfrak{F} = \{\bot\}$ (only $\emptyset$),
so $\lim_{lK} \neq \lim_{lV}$ and $\lambda_{lK} \neq \lambda_{lV}$. -/
theorem threePoint_lowerKuratowski_ne_lowerVietoris :
    lowerVietorisSetLimit threePointLimit (pure ({0} : Set (Fin 3))) = Set.univ ∧
      lowerKuratowskiSetLimit threePointLimit (pure ({0} : Set (Fin 3))) = {⊥} ∧
      lowerKuratowskiSetLimit threePointLimit ≠ lowerVietorisSetLimit threePointLimit ∧
      @lambdaLKSet (Fin 3)
          (ofLimitOp (Fin 3) threePointLimit isPretopologicalSpace_threePointLimit.1.1) ≠
        @lambdaLVSet (Fin 3)
          (ofLimitOp (Fin 3) threePointLimit isPretopologicalSpace_threePointLimit.1.1) := by
  classical
  have hLV : lowerVietorisSetLimit threePointLimit (pure ({0} : Set (Fin 3))) = Set.univ := by
    ext A
    simp only [lowerVietorisSetLimit, Set.mem_ofPred_eq, Filter.mem_pure, Set.mem_univ, iff_true]
    intro O hO ⟨x, _, hxO⟩
    exact ⟨0, rfl, open_threePoint_zero_mem_of_nonempty hO ⟨x, hxO⟩⟩
  have hLK : lowerKuratowskiSetLimit threePointLimit (pure ({0} : Set (Fin 3))) = {⊥} := by
    ext A
    simp only [lowerKuratowskiSetLimit, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hA ↦ ?_, fun hbot ↦ by subst hbot; simp⟩
    have hnot2 : (2 : Fin 3) ∉ (A : Set (Fin 3)) := by
      intro h2
      rcases hA h2 with ⟨G, hMesh, hG2⟩
      have hMem : ({0} : Set (Fin 3)) ∈
          Set.reduction (Filter.grill (pure ({0} : Set (Fin 3)))) :=
        ⟨{{0}}, Filter.mem_grill_iff.mpr fun s hs ↦ ⟨{0}, hs, rfl⟩, by simp⟩
      have h12 : ({1, 2} : Set (Fin 3)) ∈ G := hG2 (Filter.mem_principal_self _)
      rcases hMesh h12 ({0} : Set (Fin 3)) hMem with ⟨y, hy12, hy0⟩
      simp at hy12 hy0
      omega
    have hnot0 : (0 : Fin 3) ∉ (A : Set (Fin 3)) := fun h0 ↦
      hnot2 (by rw [closedSubsets_threePoint_eq_top_of_zero_mem A h0]; trivial)
    have hnot1 : (1 : Fin 3) ∉ (A : Set (Fin 3)) := by
      intro h1
      have h2 : (2 : Fin 3) ∈ (A : Set (Fin 3)) := by
        refine A.2 (F := threePointNhds 2) ?_ (le_rfl : threePointNhds 2 ≤ threePointNhds 2)
        rw [Filter.mem_grill_iff]
        intro S hS
        exact ⟨1, hS (by simp), h1⟩
      exact hnot2 h2
    refine ClosedSubsets.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
    match x with
    | ⟨0, _⟩ => exact hnot0 hx
    | ⟨1, _⟩ => exact hnot1 hx
    | ⟨2, _⟩ => exact hnot2 hx
  have hLimNe :
      lowerKuratowskiSetLimit threePointLimit ≠ lowerVietorisSetLimit threePointLimit := by
    intro hEq
    have h1 : (⊤ : ClosedSubsets threePointLimit) ∈
        lowerKuratowskiSetLimit threePointLimit (pure ({0} : Set (Fin 3))) := by
      rw [hEq, hLV]
      trivial
    rw [hLK, Set.mem_singleton_iff] at h1
    have h0 : (0 : Fin 3) ∈ ((⊥ : ClosedSubsets threePointLimit) : Set (Fin 3)) := by
      rw [← h1]
      trivial
    exact h0
  let inst := ofLimitOp (Fin 3) threePointLimit isPretopologicalSpace_threePointLimit.1.1
  let _ := inst
  have hLamNe : @lambdaLKSet (Fin 3) inst ≠ @lambdaLVSet (Fin 3) inst := by
    intro hEq
    let A : ClosedSubsets (coreflection (Fin 3)) := ⊤
    have hLKTop : @lambdaLKSet (Fin 3) inst (pure ({0} : Set (Fin 3))) A = ⊤ := by
      rw [lambdaLKSet]
      refine le_antisymm le_top (le_iSup₂_of_le (2 : Fin 3) trivial ?_)
      rw [adherence_def]
      refine le_iInf₂ fun G hMesh ↦ ?_
      have hMem : ({0} : Set (Fin 3)) ∈
          Set.reduction (Filter.grill (pure ({0} : Set (Fin 3)))) :=
        ⟨{{0}}, Filter.mem_grill_iff.mpr fun s hs ↦ ⟨{0}, hs, rfl⟩, by simp⟩
      have hnotLe : ¬ (G ≤ threePointNhds 2) := by
        intro hG2
        have h12 : ({1, 2} : Set (Fin 3)) ∈ G := hG2 (Filter.mem_principal_self _)
        rcases hMesh h12 ({0} : Set (Fin 3)) hMem with ⟨y, hy12, hy0⟩
        simp at hy12 hy0
        omega
      change (if (2 : Fin 3) ∈ threePointLimit G then (0 : ℝ≥0∞) else ⊤) ≥ ⊤
      simp [threePointLimit, hnotLe]
    have hLVZero : @lambdaLVSet (Fin 3) inst (pure ({0} : Set (Fin 3))) A = 0 := by
      rw [lambdaLVSet]
      refine le_antisymm (iSup_le fun μ ↦ ?_) bot_le
      have h10 : μ 1 ≤ μ 0 := by
        have hc := μ.isContraction (threePointNhds 1) 1
        have hZero : approach (threePointNhds 1) 1 = 0 := by
          change (if (1 : Fin 3) ∈ threePointLimit (threePointNhds 1) then (0 : ℝ≥0∞) else ⊤) = 0
          simp [threePointLimit]
        rw [hZero, ennrealApproach_map_eq_sub_iSup_iInf, tsub_le_iff_right, zero_add] at hc
        exact hc.trans (iSup₂_le fun S hS ↦ iInf₂_le 0 (hS (by simp)))
      have h21 : μ 2 ≤ μ 1 := by
        have hc := μ.isContraction (threePointNhds 2) 2
        have hZero : approach (threePointNhds 2) 2 = 0 := by
          change (if (2 : Fin 3) ∈ threePointLimit (threePointNhds 2) then (0 : ℝ≥0∞) else ⊤) = 0
          simp [threePointLimit]
        rw [hZero, ennrealApproach_map_eq_sub_iSup_iInf, tsub_le_iff_right, zero_add] at hc
        exact hc.trans (iSup₂_le fun S hS ↦ iInf₂_le 1 (hS (by simp)))
      have hSupA : (⨆ x ∈ (A : Set (Fin 3)), μ x) ≤ μ 0 := by
        refine iSup₂_le fun x _ ↦ ?_
        match x with
        | ⟨0, _⟩ => exact le_rfl
        | ⟨1, _⟩ => exact h10
        | ⟨2, _⟩ => exact h21.trans h10
      have hSup0 : μ 0 ≤ ⨆ s ∈ (pure ({0} : Set (Fin 3)) : Filter (Set (Fin 3))),
          ⨅ S ∈ s, ⨆ x ∈ S, μ x := by
        refine le_iSup₂_of_le ({{0}} : Set (Set (Fin 3))) (Filter.mem_pure.mpr rfl) ?_
        refine le_iInf₂ fun S hS ↦ ?_
        rw [Set.mem_singleton_iff.mp hS]
        exact le_iSup₂_of_le (0 : Fin 3) rfl le_rfl
      exact (tsub_eq_zero_of_le (hSupA.trans hSup0)).le
    have hContr : (⊤ : ℝ≥0∞) = 0 := by
      rw [← hLKTop, hEq, hLVZero]
    exact ENNReal.top_ne_zero hContr
  exact ⟨hLV, hLK, hLimNe, hLamNe⟩

end ThreePointExample

section DiscreteNatExample

/-- Discrete approach structure on `ℕ` assigning `0` when $\mathcal{F} \le \{x\}^\uparrow$ and
`1` otherwise (lines 1596–1602). -/
@[expose, instance_reducible]
noncomputable def discreteNatApproach : PreconvergenceApproachSpace ℕ where
  approach F x := by
    classical
    exact if F ≤ pure x then 0 else 1
  monotone_approach F G hFG x := by
    classical
    dsimp only
    by_cases hG : G ≤ pure x
    · have hF : F ≤ pure x := hFG.trans hG
      simp [hG, hF]
    · by_cases hF : F ≤ pure x <;> simp [hG, hF]

private lemma discreteNat_approach_eq (F : Filter ℕ) (x : ℕ) [Decidable (F ≤ pure x)] :
    @approach ℕ discreteNatApproach F x = if F ≤ pure x then 0 else 1 := by
  change @ite ℝ≥0∞ (F ≤ pure x) (Classical.propDecidable _) 0 1 = if F ≤ pure x then 0 else 1
  congr 1

/-- `discreteNatApproach` is an approach space on `ℕ`. -/
theorem isApproach_discreteNatApproach : @IsApproach ℕ discreteNatApproach := by
  classical
  let _ := discreteNatApproach
  have hCent : IsCentered ℕ := ⟨fun x ↦ by simp [discreteNat_approach_eq]⟩
  have hPre : IsPreApproach ℕ := by
    refine @IsPreApproach.mk ℕ discreteNatApproach hCent fun D x ↦ ?_
    simp only [discreteNat_approach_eq]
    by_cases hD : ∀ F ∈ D, F ≤ pure x
    · have hs : sSup D ≤ pure x := sSup_le hD
      simp only [hs, ↓reduceIte]
      symm
      simp only [ENNReal.iSup_eq_zero]
      intro F hFD
      simp [hD F hFD]
    · have hs : ¬ (sSup D ≤ pure x) := fun h ↦ hD fun F hFD ↦ (le_sSup hFD).trans h
      simp only [hs, ↓reduceIte]
      push Not at hD
      rcases hD with ⟨F, hFD, hFx⟩
      refine le_antisymm ?_ (iSup₂_le fun G _ ↦ by split_ifs <;> simp)
      exact le_iSup₂_of_le F hFD (by simp [hFx])
  refine @IsApproach.mk ℕ discreteNatApproach hPre fun F G x₀ ↦ ?_
  simp only [discreteNat_approach_eq]
  by_cases hFG : F.bind G ≤ pure x₀
  · simp [hFG]
  · simp only [hFG, ↓reduceIte]
    by_cases hF : F ≤ pure x₀
    · have hGx₀ : ¬ (G x₀ ≤ pure x₀) := by
        intro hG
        apply hFG
        intro S hS
        rw [Filter.mem_bind]
        exact ⟨{x₀}, hF (Filter.mem_pure.mpr rfl),
          fun t ht ↦ Set.mem_singleton_iff.mp ht ▸ hG hS⟩
      have h1 : (1 : ℝ≥0∞) ≤ ⨆ t : ℕ, (if G t ≤ pure t then (0 : ℝ≥0∞) else 1) :=
        le_iSup_of_le x₀ (by simp [hGx₀])
      exact h1.trans le_add_self
    · simp [hF]

/-- In `(ℕ, discreteNatApproach)`, $m(B) = 0$ if and only if $B$ is finite. -/
theorem discreteNat_measureOfCompactness_eq_zero_iff (B : Set ℕ) :
    @measureOfCompactness ℕ discreteNatApproach B = 0 ↔ B.Finite := by
  classical
  let _ := discreteNatApproach
  refine ⟨fun h0 ↦ ?_, fun hFin ↦ ?_⟩
  · by_contra hInf
    have hNeBot : (𝓟 B ⊓ Filter.cofinite).NeBot := by
      rw [Filter.inf_neBot_iff]
      intro S hS T hT
      rw [Filter.mem_principal] at hS
      rw [Filter.mem_cofinite] at hT
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hSub : B ⊆ Tᶜ := fun x hxB hxT ↦ by
        have hmem : x ∈ S ∩ T := ⟨hS hxB, hxT⟩
        rw [hemp] at hmem
        exact hmem
      exact hInf (hT.subset hSub)
    rcases Ultrafilter.exists_le (𝓟 B ⊓ Filter.cofinite) with ⟨U, hU⟩
    have hBU : B ∈ U := Filter.le_principal_iff.mp (hU.trans inf_le_left)
    have hCof : (U : Filter ℕ) ≤ Filter.cofinite := hU.trans inf_le_right
    have hInfOne : (1 : ℝ≥0∞) ≤ ⨅ x ∈ B, approach (U : Filter ℕ) x := by
      refine le_iInf₂ fun x _ ↦ ?_
      have hNotPure : ¬ ((U : Filter ℕ) ≤ pure x) := by
        intro hUx
        have hinter : ({x}ᶜ ∩ {x} : Set ℕ) ∈ (U : Filter ℕ) :=
          Filter.inter_mem
            (hCof (Filter.mem_cofinite.mpr (by simp)))
            (hUx (Filter.mem_pure.mpr rfl))
        rw [Set.compl_inter_self] at hinter
        exact Filter.empty_notMem (U : Filter ℕ) hinter
      simp [discreteNat_approach_eq, hNotPure]
    have hOneLe : (1 : ℝ≥0∞) ≤ 0 := by
      rw [← h0, measureOfCompactness_def]
      exact hInfOne.trans (le_iSup₂_of_le U hBU le_rfl)
    exact not_lt_of_ge hOneLe zero_lt_one
  · by_cases hB : B.Nonempty
    · rw [measureOfCompactness_def]
      refine le_antisymm (iSup₂_le fun U hBU ↦ ?_) bot_le
      have hex : ∃ x ∈ B, (U : Filter ℕ) ≤ pure x := by
        by_contra hall
        push Not at hall
        have hMem : (⋃ x ∈ hFin.toFinset, ({x} : Set ℕ)) ∈ U := by
          refine Filter.mem_of_superset hBU fun x hx ↦ ?_
          exact Set.mem_iUnion₂.mpr ⟨x, hFin.mem_toFinset.mpr hx, rfl⟩
        have hFinUnion : ∀ S : Finset ℕ, (⋃ x ∈ S, ({x} : Set ℕ)) ∈ U →
            ∃ x ∈ S, ({x} : Set ℕ) ∈ U := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro hE
            simp at hE
          | insert a s _ ih =>
            intro hIns
            rw [Finset.set_biUnion_insert] at hIns
            rcases Ultrafilter.union_mem_iff.mp hIns with ha | hs
            · exact ⟨a, Finset.mem_insert_self a s, ha⟩
            · rcases ih hs with ⟨x, hxs, hxU⟩
              exact ⟨x, Finset.mem_insert_of_mem hxs, hxU⟩
        rcases hFinUnion hFin.toFinset hMem with ⟨x, hxFin, hxU⟩
        exact hall x (hFin.mem_toFinset.mp hxFin) (Filter.le_pure_iff.mpr hxU)
      rcases hex with ⟨x, hxB, hUx⟩
      refine (iInf₂_le x hxB).trans ?_
      simp [discreteNat_approach_eq, hUx]
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      subst hB
      exact measureOfCompactness_empty

/-- Singleton `{n}` as a closed subset in `(ℕ, discreteNatApproach)`. -/
@[expose] noncomputable def discreteNatClosedSingleton (n : ℕ) :
    @ClosedSubsets ℕ (@coreflection ℕ discreteNatApproach) :=
  ⟨{n}, by
    classical
    let _ := discreteNatApproach
    intro G hG x hx
    have hGx : G ≤ pure x := by
      by_contra hnot
      rw [mem_coreflection_iff, discreteNat_approach_eq] at hx
      simp [hnot] at hx
    rcases (Filter.mem_grill_iff.mp hG) ({x} : Set ℕ) (hGx (Filter.mem_pure.mpr rfl)) with
      ⟨y, hyx, hyn⟩
    rw [Set.mem_singleton_iff.mp hyx] at hyn
    exact hyn⟩

/-- Tail filter on $\mathcal{C}_{\mathbb{N}}$ generated by
$\{\{\{n\} : n \ge k\} : k \in \mathbb{N}\}$. -/
@[expose] noncomputable def discreteNatTailFilter :
    Filter (@ClosedSubsets ℕ (@coreflection ℕ discreteNatApproach)) :=
  Filter.map discreteNatClosedSingleton Filter.atTop

private lemma discreteNat_measureOfCompactness_eq_one_of_infinite {H : Set ℕ}
    (hInf : H.Infinite) :
    @measureOfCompactness ℕ discreteNatApproach H = 1 := by
  classical
  let _ := discreteNatApproach
  refine le_antisymm ?_ ?_
  · rw [measureOfCompactness_def]
    refine iSup₂_le fun U _ ↦ ?_
    rcases hInf.nonempty with ⟨x, hx⟩
    refine (iInf₂_le x hx).trans ?_
    simp only [discreteNat_approach_eq]
    split_ifs <;> simp
  · have hne0 : measureOfCompactness H ≠ 0 := fun h0 ↦
      hInf ((discreteNat_measureOfCompactness_eq_zero_iff H).mp h0)
    rw [measureOfCompactness_def] at hne0 ⊢
    by_contra hlt
    push Not at hlt
    apply hne0
    refine le_antisymm (iSup₂_le fun U hHU ↦ ?_) bot_le
    have hInfLt : (⨅ x ∈ H, approach (U : Filter ℕ) x) < 1 :=
      lt_of_le_of_lt (le_iSup₂_of_le U hHU le_rfl) hlt
    by_contra hPos
    refine not_le_of_gt hInfLt (le_iInf₂ fun x _ ↦ ?_)
    simp only [discreteNat_approach_eq]
    split_ifs with hUx
    · exfalso
      apply hPos
      have hxH : x ∈ H := by
        by_contra hxH
        have hMem : ({x}ᶜ : Set ℕ) ∈ (U : Filter ℕ) :=
          Filter.mem_of_superset hHU fun y hy hxy ↦ hxH (hxy ▸ hy)
        have hinter : ({x}ᶜ ∩ {x} : Set ℕ) ∈ (U : Filter ℕ) :=
          Filter.inter_mem hMem (hUx (Filter.mem_pure.mpr rfl))
        rw [Set.compl_inter_self] at hinter
        exact Filter.empty_notMem (U : Filter ℕ) hinter
      have h0 : approach (U : Filter ℕ) x = 0 := by
        rw [discreteNat_approach_eq]
        simp [hUx]
      exact (iInf₂_le (f := fun y (_ : y ∈ H) ↦ approach (U : Filter ℕ) y) x hxH).trans h0.le
    · exact le_rfl

/-- Example (lines 1593–1621): in `(ℕ, discreteNatApproach)`,
$\lambda_{uF}(\mathfrak{F})(\emptyset) = 1$ whereas
$\lambda_{\mathcal{L}_{uF}}(\mathfrak{F})(\emptyset) = 0$, so
$\lambda_{uF} \neq \lambda_{\mathcal{L}_{uF}}$. -/
theorem discreteNat_lambdaUF_ne_lambdaUFFrame :
    @lambdaUF ℕ discreteNatApproach (@coreflection ℕ discreteNatApproach)
        discreteNatTailFilter ⊥ = 1 ∧
      @lambdaUFFrame ℕ discreteNatApproach discreteNatTailFilter ⊥ = 0 ∧
      @lambdaUF ℕ discreteNatApproach (@coreflection ℕ discreteNatApproach) ≠
        @lambdaUFFrame ℕ discreteNatApproach := by
  classical
  let _ := discreteNatApproach
  have hUF : @lambdaUF ℕ discreteNatApproach (@coreflection ℕ discreteNatApproach)
      discreteNatTailFilter ⊥ = 1 := by
    rw [lambdaUF_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun H hH ↦ iSup_le fun _ ↦ ?_
      have hInf : H.Infinite := by
        intro hFin
        let k : ℕ := hFin.toFinset.sup id + 1
        let s := discreteNatClosedSingleton '' Set.Ici k
        have hs : s ∈ discreteNatTailFilter :=
          Filter.image_mem_map (Filter.mem_atTop k)
        rcases hH (⋃₀ (((↑) : ClosedSubsets (coreflection ℕ) → Set ℕ) '' s))
          (mem_closedReduction_iff.mpr ⟨s, hs, rfl⟩) with ⟨x, hxH, hxU⟩
        rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨_, ⟨n, hnk, rfl⟩, rfl⟩, hxn⟩
        have hEq : x = n := hxn
        subst hEq
        have hle : x ≤ hFin.toFinset.sup id :=
          Finset.le_sup (f := id) (hFin.mem_toFinset.mpr hxH)
        exact not_le_of_gt (Nat.lt_succ_of_le hle) hnk
      rw [discreteNat_measureOfCompactness_eq_one_of_infinite hInf, inv_one]
    · have hUnivGrill : Set.univ ∈ Set.grill (closedReduction discreteNatTailFilter) := by
        intro U hU
        rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
        rcases Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs) with ⟨k, hk⟩
        exact ⟨k, trivial, Set.mem_sUnion.mpr
          ⟨(discreteNatClosedSingleton k : Set ℕ),
            ⟨discreteNatClosedSingleton k, hk k le_rfl, rfl⟩, rfl⟩⟩
      have hSub : Set.univ ⊆ ((⊥ : ClosedSubsets (coreflection ℕ)) : Set ℕ)ᶜ := by
        rw [ClosedSubsets.coe_bot, Set.compl_empty]
      calc
        (1 : ℝ≥0∞) = (measureOfCompactness (Set.univ : Set ℕ))⁻¹ := by
          rw [discreteNat_measureOfCompactness_eq_one_of_infinite Set.infinite_univ, inv_one]
        _ ≤ _ := le_iSup₂_of_le Set.univ hUnivGrill
          (le_iSup (fun _ : Set.univ ⊆ ((⊥ : ClosedSubsets (coreflection ℕ)) : Set ℕ)ᶜ ↦
            (measureOfCompactness (Set.univ : Set ℕ))⁻¹) hSub)
  have hUFFrame : @lambdaUFFrame ℕ discreteNatApproach discreteNatTailFilter ⊥ = 0 := by
    rw [lambdaUFFrame_eq_iSup]
    refine le_antisymm (iSup₂_le fun μ B ↦ iSup_le fun hB0 ↦ ?_) bot_le
    have hBFin : (B : Set ℕ).Finite :=
      (discreteNat_measureOfCompactness_eq_zero_iff (B : Set ℕ)).mp hB0
    let k : ℕ := hBFin.toFinset.sup id + 1
    let s := discreteNatClosedSingleton '' Set.Ici k
    have hs : s ∈ discreteNatTailFilter := Filter.image_mem_map (Filter.mem_atTop k)
    have hTop : (⊤ : ℝ≥0∞) ≤ ⨆ s' ∈ discreteNatTailFilter,
        ⨅ C ∈ s', restrictedLowerRegularInf μ (B : Set ℕ) C := by
      refine le_iSup₂_of_le s hs (le_iInf₂ fun C hCs ↦ ?_)
      rcases hCs with ⟨n, hnk, rfl⟩
      have hDisj : ((discreteNatClosedSingleton n : Set ℕ) ∩ (B : Set ℕ)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxn hxB
        have hEq : x = n := hxn
        subst hEq
        have hle : x ≤ hBFin.toFinset.sup id :=
          Finset.le_sup (f := id) (hBFin.mem_toFinset.mpr hxB)
        exact not_le_of_gt (Nat.lt_succ_of_le hle) hnk
      rw [restrictedLowerRegularInf_def, hDisj]
      simp
    rw [le_antisymm le_top hTop, ENNReal.sub_top]
  have hNe : @lambdaUF ℕ discreteNatApproach (@coreflection ℕ discreteNatApproach) ≠
      @lambdaUFFrame ℕ discreteNatApproach := by
    intro hEq
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← hUF, hEq, hUFFrame]
    exact one_ne_zero h1
  exact ⟨hUF, hUFFrame, hNe⟩

end DiscreteNatExample

section FellApproachAndNets

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Fell convergence approach distance
$\lambda_{\bar{F}}\mathfrak{F}(A) = \lambda_{uF}\mathfrak{F}(A) \vee \lambda_{lK}\mathfrak{F}(A)$
on $\mathcal{C}_{c(\lambda)}$. -/
@[expose] noncomputable def lambdaFBar
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  lambdaUF FF A ⊔ ⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x

/-- Definitional unfolding of `lambdaFBar`. -/
lemma lambdaFBar_def
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaFBar FF A =
      lambdaUF FF A ⊔ ⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x :=
  rfl

/-- Alternative Fell convergence approach distance
$\lambda_F\mathfrak{F}(A) = \lambda_{uF}\mathfrak{F}(A) \vee \lambda_{lV}\mathfrak{F}(A)$
on $\mathcal{C}_{c(\lambda)}$. -/
@[expose] noncomputable def lambdaF
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  lambdaUF FF A ⊔ lambdaLV FF A

/-- Definitional unfolding of `lambdaF`. -/
lemma lambdaF_def
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaF FF A = lambdaUF FF A ⊔ lambdaLV FF A :=
  rfl

variable (X) in
/-- Preconvergence approach structure $\lambda_{\bar{F}}$ on $\mathcal{C}_{c(\lambda)}$. -/
@[expose, instance_reducible]
noncomputable def lambdaFBarSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaFBar
  monotone_approach FF GG hFG A := by
    refine sup_le_sup (lambdaUF_mono hFG A) (iSup₂_le fun x hxA ↦ ?_)
    refine le_trans ?_ (le_iSup₂_of_le x hxA le_rfl)
    refine adherence_mono_family (fun U hU ↦ ?_) x
    rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
    exact mem_closedReduction_grill_iff.mpr ⟨H, Filter.grill_mono_filter hFG hH, rfl⟩

/-- Evaluation of `approach` on `lambdaFBarSpace X`. -/
@[simp]
lemma lambdaFBarSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaFBarSpace X) FF A = lambdaFBar FF A :=
  rfl

variable (X) in
/-- Preconvergence approach structure $\lambda_F$ on $\mathcal{C}_{c(\lambda)}$. -/
@[expose, instance_reducible]
noncomputable def lambdaFSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaF
  monotone_approach _ _ hFG A :=
    sup_le_sup (lambdaUF_mono hFG A)
      ((lambdaLVSpace X).monotone_approach hFG A)

/-- Evaluation of `approach` on `lambdaFSpace X`. -/
@[simp]
lemma lambdaFSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaFSpace X) FF A = lambdaF FF A :=
  rfl

/-- Ordering $\lambda_F \le \lambda_{\bar{F}}$ (line 1636): for any preconvergence approach space
$(X, \lambda)$, $\lambda_F\mathfrak{F}(A) \le \lambda_{\bar{F}}\mathfrak{F}(A)$. -/
theorem lambdaF_le_lambdaFBar
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaF FF A ≤ lambdaFBar FF A :=
  sup_le_sup_left (lambdaLV_le_lowerKuratowski FF A) (lambdaUF FF A)

/-- Ordering $\lambda_{\bar{F}} \le \lambda_K$ (line 1636):
$\lambda_{\bar{F}}\mathfrak{F}(A) \le \lambda_{uK}\mathfrak{F}(A) \vee
\lambda_{lK}\mathfrak{F}(A)$. -/
theorem lambdaFBar_le_kuratowski
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaFBar FF A ≤
      (⨆ x ∈ (A : Set X)ᶜ, (adherence (closedReduction FF) x)⁻¹) ⊔
        (⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x) :=
  sup_le_sup_right (lambdaUF_le_upperKuratowski FF A) _

/-- Coincidence $\lambda_F = \lambda_{\bar{F}}$ whenever $(X, \lambda)$ is an approach space. -/
theorem lambdaF_eq_lambdaFBar_of_isApproach [IsApproach X]
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaF FF A = lambdaFBar FF A := by
  rw [lambdaF_def, lambdaFBar_def, lambdaLV_eq_lowerKuratowski]

/-- Remark (lines 1642–1656): net convergence approach evaluation
$\lambda_H(\mathcal{A})(C) := \lambda_H(\mathfrak{F}_{\mathcal{A}})(C)$ on `ClosedSubsets L`
via the eventuality filter `netFilter A`. -/
@[expose] noncomputable def hyperspaceNetApproach {L : Filter X → Set X}
    (lamH : Filter (ClosedSubsets L) → ClosedSubsets L → ℝ≥0∞)
    {Λ : Type*} [Preorder Λ]
    (A : Λ → ClosedSubsets L) (C : ClosedSubsets L) : ℝ≥0∞ :=
  lamH (netFilter A) C

omit [PreconvergenceApproachSpace X] in
/-- Definitional unfolding of `hyperspaceNetApproach`. -/
lemma hyperspaceNetApproach_def {L : Filter X → Set X}
    (lamH : Filter (ClosedSubsets L) → ClosedSubsets L → ℝ≥0∞)
    {Λ : Type*} [Preorder Λ]
    (A : Λ → ClosedSubsets L) (C : ClosedSubsets L) :
    hyperspaceNetApproach lamH A C = lamH (netFilter A) C :=
  rfl

end FellApproachAndNets

end Papers.arxiv_2602_12149
