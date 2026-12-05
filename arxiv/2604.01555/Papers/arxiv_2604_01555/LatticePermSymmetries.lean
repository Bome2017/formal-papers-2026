module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.HeisenbergModels
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import PaperLib.Algebra.Star.HermitianSquares
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Lattice, Axis-Permutation, and U(1) Symmetries and SDP Block-Size Reductions

Formalizes Sections 4.2.4–4.2.6, Table 2, and U(1) invariance (§5.1) from
Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2604_01555
open Complex Matrix Finset
open Equiv (Perm)
open StarAlgebra (IsSumOfHermitianSquares IsState)
open scoped ComplexOrder MatrixOrder

/-! ### 1. Site Permutations, Lattice Translations, Mirror, and Dihedral Symmetries -/
section SiteAndLatticeSymmetries
variable {N : ℕ}

private noncomputable def mkAut (f g : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N)
  (hgf : ∀ i a, g (f (sigma i a)) = sigma i a) (hfg : ∀ i a, f (g (sigma i a)) = sigma i a) :
  PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N :=
  StarAlgEquiv.ofStarAlgHom f g (pauliAlgebra_hom_ext hgf) (pauliAlgebra_hom_ext hfg)
private lemma eqExt {e₁ e₂ : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N}
  (h : ∀ i a, e₁ (sigma i a) = e₂ (sigma i a)) : e₁ = e₂ := StarAlgEquiv.ext fun x ↦
  DFunLike.congr_fun (pauliAlgebra_hom_ext (f := e₁.toStarAlgHom) (g := e₂.toStarAlgHom) h) x
private lemma degPerm (f g : PauliAlgebra N) (σ : PauliString N ≃ PauliString N)
  (hd : ∀ p, pauliStringDeg (σ p) = pauliStringDeg p)
  (hc : ∀ p, pauliCoeff p g = pauliCoeff (σ.symm p) f) : pauliDeg g = pauliDeg f :=
  le_antisymm (pauliDeg_le_iff.mpr fun p hp ↦ σ.apply_symm_apply p ▸ (hd (σ.symm p)).symm ▸
      pauliDeg_le_iff.mp le_rfl (σ.symm p) (hc p ▸ hp)) (pauliDeg_le_iff.mpr fun p hp ↦ hd p ▸
      pauliDeg_le_iff.mp le_rfl (σ p) (by rwa [hc, σ.symm_apply_apply]))
private def mpT : Option PauliAxis → Option PauliAxis → PauliPhase × Option PauliAxis
  | none, v => (.one, v) | u, none => (.one, u) | some .x, some .x => (.one, none)
  | some .y, some .y => (.one, none) | some .z, some .z => (.one, none)
  | some .x, some .y => (.i, some .z) | some .y, some .x => (.negI, some .z)
  | some .y, some .z => (.i, some .x) | some .z, some .y => (.negI, some .x)
  | some .z, some .x => (.i, some .y) | some .x, some .z => (.negI, some .y)
private lemma mpEq (u v : Option PauliAxis) : mulOptionPauli u v = mpT u v := by
  have h (c : PauliPhase) (w) (ht : (pauliOptionMatrix u * pauliOptionMatrix v * pauliOptionMatrix
      w).trace = c.toComplex * 2) : mulOptionPauli u v = (c, w) := by
    rw [pauliOptionMatrix_mul, Matrix.smul_mul, Matrix.trace_smul, trace_pauliOptionMatrix_mul,
        smul_eq_mul] at ht; split_ifs at ht with hw
    exacts [Prod.ext (PauliPhase.toComplex_injective (mul_right_cancel₀ two_ne_zero ht)) hw,
        by simp [c.toComplex_ne_zero] at ht]
  apply h; rcases u with _ | ⟨_ | _ | _⟩ <;> rcases v with _ | ⟨_ | _ | _⟩ <;>
    simp [pauliOptionMatrix_some, pauliOptionMatrix_none, pauliMatrix_mul_self,
      pauliMatrix_x_mul_y, pauliMatrix_y_mul_x, pauliMatrix_y_mul_z, pauliMatrix_z_mul_y,
      pauliMatrix_z_mul_x, pauliMatrix_x_mul_z, Matrix.trace_smul, PauliPhase.toComplex_def]
private lemma nsP {w₁ w₂ : List (PauliGen N)} (h : w₁.Perm w₂) : normalString w₁ = normalString
  w₂ := by
  rw [normalString_def, normalString_def]; induction h with
    | nil => rfl | trans _ _ h1 h2 => exact h1.trans h2
    | cons g _ ih =>
      cases g; funext s; simp only [reduceWord_cons, mulPauliString_snd_apply, ih]
    | swap g₁ g₂ _ =>
      cases g₁; cases g₂; funext s; simp only [reduceWord_cons, mulPauliString_snd_apply]
      exact (by simp only [mpEq]; decide : ∀ u v w, (mulOptionPauli u (mulOptionPauli v w).2).2 =
          (mulOptionPauli v (mulOptionPauli u w).2).2) _ _ _
private lemma imgEq (π : Perm (Fin N)) {B : Finset (PauliString N)}
  (hB : ∀ p ∈ B, p ∘ π.symm ∈ B) : B.image (· ∘ π.symm) = B :=
  eq_of_subset_of_card_le (image_subset_iff.mpr hB) (by
      rw [card_image_of_injective _ fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (π i)])
private noncomputable def spH (π : Perm (Fin N)) : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N :=
  pauliAlgebraLift (fun i a ↦ sigma (π i) a) (fun i a ↦ isSelfAdjoint_sigma (π i) a) (fun i a ↦
      sigma_sq (π i) a) (fun i ↦ sigma_x_mul_y (π i)) (fun i ↦ sigma_y_mul_z (π i)) (fun i ↦
      sigma_z_mul_x (π i)) (fun i _ _ hab ↦ sigma_anticomm (i := π i) hab) (fun _ _ hij b c ↦
      sigma_mul_comm_of_ne (π.injective.ne hij) b c)
/-- `*`-automorphism of `PauliAlgebra N` induced by a site permutation `π : Perm (Fin N)`. -/
noncomputable def sitePermAut (π : Perm (Fin N)) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N :=
  mkAut (spH π) (spH π.symm) (fun _ _ ↦ by simp [spH]) (fun _ _ ↦ by simp [spH])
@[simp, grind =] theorem sitePermAut_sigma (π : Perm (Fin N)) (i : Fin N) (a : PauliAxis) :
  sitePermAut π (sigma i a) = sigma (π i) a := by simp [sitePermAut, mkAut, spH]
theorem sitePermAut_one : sitePermAut (1 : Perm (Fin N)) = 1 := eqExt fun _ _ ↦ by simp
theorem sitePermAut_mul (π₁ π₂ : Perm (Fin N)) : sitePermAut (π₁ * π₂) = sitePermAut π₁ *
  sitePermAut π₂ := eqExt fun _ _ ↦ by simp
theorem sitePermAut_symm (π : Perm (Fin N)) : (sitePermAut π).symm = sitePermAut π.symm :=
  eqExt fun _ _ ↦ by rw [(sitePermAut π).symm_apply_eq]; simp
/-- Group homomorphism `Perm (Fin N) →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N)`. -/
noncomputable def sitePermAutHom (N : ℕ) : Perm (Fin N) →* (PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra
  N) := { toFun := sitePermAut, map_one' := sitePermAut_one, map_mul' := sitePermAut_mul }
@[simp, grind =] theorem sitePermAutHom_apply (π : Perm (Fin N)) : sitePermAutHom N π =
  sitePermAut π := (rfl)
theorem sitePermAut_pauliMonomial (π : Perm (Fin N)) (p : PauliString N) : sitePermAut π
  (pauliMonomial p) = pauliMonomial (p ∘ π.symm) := by
  have nd := (List.nodup_finRange N).map π.injective
  have hp : ((List.finRange N).map π).Perm (List.finRange N) := (List.perm_ext_iff_of_nodup nd
      (List.nodup_finRange N)).mpr fun _ ↦ by simp [← Equiv.eq_symm_apply]
  rw [pauliMonomial_def, pauliMonomial_def, map_list_prod, List.map_map, show (List.finRange
      N).map (⇑(sitePermAut π) ∘ fun i ↦ sigmaOption i (p i)) = ((List.finRange N).map π).map
    fun j ↦ sigmaOption j ((p ∘ π.symm) j) from by
      rw [List.map_map]; exact List.map_congr_left fun i _ ↦ by cases hpi : p i <;> simp [hpi],
    (hp.map fun j ↦ sigmaOption j ((p ∘ π.symm) j)).prod_eq' (List.pairwise_map.mpr <|
      nd.pairwise_of_forall_ne fun _ _ _ _ h ↦ sigmaOption_mul_comm_of_ne h _ _)]
private lemma sComp (π : Perm (Fin N)) (i : Fin N) (a : PauliAxis) : singlePauliString i a ∘
  π.symm = singlePauliString (π i) a := funext fun s ↦ by
      by_cases h : s = π i <;> simp [singlePauliString_def, h, Equiv.symm_apply_eq]
private lemma nsMP (π : Perm (Fin N)) (w : List (PauliGen N)) : normalString (w.map fun g ↦ (π
  g.1, g.2)) = (normalString w) ∘ π.symm :=
  List.rec (by simp [normalString_def]; rfl) (fun ⟨i, a⟩ _ ih ↦ by
      simp only [List.map_cons, normalString_def, reduceWord_cons] at ih ⊢
      funext s; simp only [Function.comp_apply, mulPauliString_snd_apply, ih, ← sComp]) w
theorem pauliStringDeg_comp_equiv (π : Perm (Fin N)) (p : PauliString N) : pauliStringDeg (p ∘
  π.symm) = pauliStringDeg p := by
  rw [pauliStringDeg_def, pauliStringDeg_def, show pauliStringSupport (p ∘ π.symm) =
      (pauliStringSupport p).map π.toEmbedding from by ext; simp [mem_pauliStringSupport],
      card_map]
theorem pauliCoeff_sitePermAut (π : Perm (Fin N)) (p : PauliString N) (f : PauliAlgebra N) :
  pauliCoeff p (sitePermAut π f) = pauliCoeff (p ∘ π) f := by
  conv_lhs => rw [eq_sum_pauliCoeff f, map_sum]
  simp [sitePermAut_pauliMonomial, show ∀ q : PauliString N, q ∘ π.symm = p ↔ q = p ∘ π from
      fun _ ↦ ⟨fun h ↦ h ▸ by ext; simp, fun h ↦ h ▸ by ext; simp⟩]
theorem pauliDeg_sitePermAut (π : Perm (Fin N)) (f : PauliAlgebra N) : pauliDeg (sitePermAut π f)
  = pauliDeg f := degPerm f (sitePermAut π f) ⟨(· ∘ π.symm), (· ∘ π), fun _ ↦ by ext; simp,
  fun _ ↦ by ext; simp⟩ (pauliStringDeg_comp_equiv π) (fun p ↦ pauliCoeff_sitePermAut π p f)
theorem pauliDeg_sitePermAut_le (π : Perm (Fin N)) (f : PauliAlgebra N) : pauliDeg (sitePermAut π
  f) ≤ pauliDeg f := (pauliDeg_sitePermAut π f).le
theorem sitePermAut_pair_sum (π : Perm (Fin N)) (i j : Fin N) : sitePermAut π (∑ a : PauliAxis,
  sigma i a * sigma j a) = ∑ a : PauliAxis, sigma (π i) a * sigma (π j) a := by simp [map_sum]
theorem pair_sum_comm (i j : Fin N) : (∑ a : PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis,
  sigma j a * sigma i a :=
  sum_congr rfl fun a _ ↦ if hij : i = j then by subst hij; rfl else sigma_mul_comm_of_ne hij a a
theorem sitePermAut_sum_pair_of_equiv {κ : Type*} [Fintype κ] (π : Perm (Fin N)) (u v : κ → Fin N)
  (e : κ ≃ κ) (he : ∀ k, (π (u k) = u (e k) ∧ π (v k) = v (e k)) ∨ (π (u k) = v (e k) ∧ π (v k) =
  u (e k))) : sitePermAut π (∑ k : κ, ∑ a : PauliAxis, sigma (u k) a * sigma (v k) a) = ∑ k : κ, ∑
  a : PauliAxis, sigma (u k) a * sigma (v k) a := by
  rw [map_sum]; refine (sum_congr rfl fun k _ ↦ ?_).trans (Equiv.sum_comp e _)
  rw [sitePermAut_pair_sum]; rcases he k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, pair_sum_comm]
theorem stringSign_comp_equiv (π : Perm (Fin N)) (s : PauliAxis → ℤˣ) (p : PauliString N) :
  stringSign s (p ∘ π.symm) = stringSign s p := (stringSign_def _ _).trans ((Equiv.prod_comp
  π.symm fun i ↦ Option.elim (p i) 1 s).trans (stringSign_def _ _).symm)
theorem modelSignClass_comp_equiv (π : Perm (Fin N)) (p : PauliString N) : modelSignClass (p ∘
  π.symm) = modelSignClass p := by simp [modelSignClass_def, stringSign_comp_equiv]
theorem signSubbasis_image_comp_equiv (π : Perm (Fin N)) (B : Finset (PauliString N))
  (i : Fin 4) : signSubbasis (B.image (· ∘ π.symm)) i = (signSubbasis B i).image (· ∘
  π.symm) := by
  rw [signSubbasis_def, signSubbasis_def, filter_image]
  simp only [Function.comp_def, show ∀ a : PauliString N, modelSignClass (fun x ↦ a (π.symm x)) =
      modelSignClass a from modelSignClass_comp_equiv π]
theorem comp_equiv_mem_signSubbasis (π : Perm (Fin N)) {B : Finset (PauliString N)}
  (hB : ∀ p ∈ B, p ∘ π.symm ∈ B) (i : Fin 4) {p : PauliString N} (hp : p ∈ signSubbasis B i) : p ∘
  π.symm ∈ signSubbasis B i := mem_signSubbasis.mpr ⟨hB p (mem_signSubbasis.mp hp).1,
  (modelSignClass_comp_equiv π p).trans (mem_signSubbasis.mp hp).2⟩
private lemma spCg (π : Perm (Fin N)) (φ : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N) (hφ : ∀ i a,
  sitePermAut π (φ (sigma i a)) = φ (sitePermAut π (sigma i a))) (x : PauliAlgebra N) :
  sitePermAut π (φ x) = φ (sitePermAut π x) :=
  DFunLike.congr_fun (pauliAlgebra_hom_ext (f := (sitePermAut π).toStarAlgHom.comp φ.toStarAlgHom)
      (g := φ.toStarAlgHom.comp (sitePermAut π).toStarAlgHom) hφ) x
theorem sitePermAut_comm_signFlipXY (π : Perm (Fin N)) (x : PauliAlgebra N) : sitePermAut π
  (signFlipXY N x) = signFlipXY N (sitePermAut π x) := spCg π _ (by simp) x
theorem sitePermAut_comm_signFlipYZ (π : Perm (Fin N)) (x : PauliAlgebra N) : sitePermAut π
  (signFlipYZ N x) = signFlipYZ N (sitePermAut π x) := spCg π _ (by simp) x
theorem sitePermAut_comm_signFlipZX (π : Perm (Fin N)) (x : PauliAlgebra N) : sitePermAut π
  (signFlipZX N x) = signFlipZX N (sitePermAut π x) := spCg π _ (by simp) x
private lemma map1D {L d r} [NeZero L] (F : PauliString L → PauliString L) (h1 : ∀ j < d + 1, ∀ i
  a, ∃ i' a', F (contigPauliString i j a) = contigPauliString i' j a') (h2 : 2 ≤ d → ∀ j ∈ Icc 2
  r, ∀ i a b, F (twoSitePauliString i (shiftFin i j) a b) ∈ sparseBasis1D L d r) {p}
  (hp : p ∈ sparseBasis1D L d r) : F p ∈ sparseBasis1D L d r := by
  rw [sparseBasis1D_def] at hp; rcases mem_union.mp hp with hp | hp
  · simp only [mem_biUnion, mem_range, mem_univ, mem_image, true_and] at hp
    rcases hp with ⟨j, hj, i, a, rfl⟩; obtain ⟨i', a', ha'⟩ := h1 j hj i a
    simpa [sparseBasis1D_def] using Or.inl ⟨j, by omega, i', a', ha'.symm⟩
  · split_ifs at hp with hd
    · simp only [mem_biUnion, mem_univ, mem_image, true_and] at hp
      rcases hp with ⟨j, hj, i, a, b, rfl⟩; exact h2 hd j hj i a b
    { simp at hp }
private lemma two1D {L d r : ℕ} [NeZero L] (hd : 2 ≤ d) {j : ℕ} (hj : j ∈ Icc 2 r) (i : Fin L) (a
  b : PauliAxis) : twoSitePauliString i (shiftFin i j) a b ∈ sparseBasis1D L d r := by
  simp only [sparseBasis1D_def, mem_union, ite_eq_left_iff.mpr fun h ↦ absurd hd h, mem_biUnion,
      mem_univ, mem_image, true_and]; exact Or.inr ⟨j, hj, i, a, b, rfl⟩
/-- 1D periodic lattice translation permutation `i ↦ i + k` on `Fin L`. -/
def trans1DPerm {L : ℕ} [NeZero L] (k : Fin L) : Perm (Fin L) := Equiv.addRight k
theorem trans1DPerm_apply {L : ℕ} [NeZero L] (k i : Fin L) : trans1DPerm k i = i + k := (rfl)
/-- 1D periodic translation `*`-automorphism `υ_k : σ_iᵃ ↦ σ_{i+k}ᵃ`. -/
noncomputable def trans1D {L : ℕ} [NeZero L] (k : Fin L) : PauliAlgebra L ≃⋆ₐ[ℂ] PauliAlgebra L :=
  sitePermAut (trans1DPerm k)
theorem trans1D_def {L : ℕ} [NeZero L] (k : Fin L) : trans1D k = sitePermAut (trans1DPerm k) :=
  (rfl)
@[simp, grind =] theorem trans1D_sigma {L : ℕ} [NeZero L] (k i : Fin L) (a : PauliAxis) : trans1D
  k (sigma i a) = sigma (i + k) a := sitePermAut_sigma (trans1DPerm k) i a
theorem trans1D_zero (L : ℕ) [NeZero L] : trans1D (0 : Fin L) = 1 := eqExt fun _ _ ↦ by simp
theorem trans1D_add {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) : trans1D (k₁ + k₂) = trans1D k₁ * trans1D
  k₂ := eqExt fun _ _ ↦ by simp [add_assoc, add_comm k₁ k₂]
theorem trans1D_symm {L : ℕ} [NeZero L] (k : Fin L) : (trans1D k).symm = trans1D (-k) :=
  eqExt fun _ _ ↦ by rw [(trans1D k).symm_apply_eq]; simp
theorem trans1D_pauliMonomial {L : ℕ} [NeZero L] (k : Fin L) (p : PauliString L) : trans1D k
  (pauliMonomial p) = pauliMonomial (fun i ↦ p (i - k)) := by
  rw [trans1D_def, sitePermAut_pauliMonomial]; congr 1; funext i; simp
    [trans1DPerm, sub_eq_add_neg]
theorem pauliDeg_trans1D {L : ℕ} [NeZero L] (k : Fin L) (x : PauliAlgebra L) : pauliDeg (trans1D k
  x) = pauliDeg x := pauliDeg_sitePermAut (trans1DPerm k) x
private lemma t1S {L : ℕ} [NeZero L] (k m : Fin L) : trans1D k (∑ i : Fin L, ∑ a : PauliAxis,
  sigma i a * sigma (i + m) a) = ∑ i : Fin L, ∑ a : PauliAxis, sigma i a * sigma (i + m) a :=
  sitePermAut_sum_pair_of_equiv (trans1DPerm k) (fun i ↦ i) (fun i ↦ i + m) (Equiv.addRight k)
      fun i ↦ Or.inl ⟨rfl, by simp [trans1DPerm_apply, add_right_comm]⟩
theorem trans1D_heisenberg1D (L : ℕ) [NeZero L] (k : Fin L) : trans1D k (heisenberg1D L) =
  heisenberg1D L := by rw [heisenberg1D_def, map_smul, t1S]
theorem trans1D_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) (k : Fin L) : trans1D k
  (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ := by
  simp only [heisenbergJ1J2_1D_def, map_smul, sum_add_distrib, ← smul_sum, map_add, t1S k]
theorem comp_trans1D_mem_sparseBasis1D {L d r : ℕ} [NeZero L] (k : Fin L) {p : PauliString L}
  (hp : p ∈ sparseBasis1D L d r) : p ∘ (trans1DPerm k).symm ∈ sparseBasis1D L d r := by
  refine map1D (· ∘ (trans1DPerm k).symm) (fun j _ i a ↦ ⟨i + k, a, funext fun s ↦ by
      simp [trans1DPerm, Equiv.addRight_symm, contigPauliString_def, show s + -k - i = s - (i + k)
          by abel]⟩) (fun hd j hj i a b ↦ ?_) hp
  rw [twoSitePauliString_def, ← nsMP]; simpa [trans1DPerm_apply, shiftFin_def, add_right_comm, ←
      twoSitePauliString_def] using two1D hd hj (i + k) a b
theorem image_trans1D_sparseBasis1D {L d r : ℕ} [NeZero L] (k : Fin L) : (sparseBasis1D L d
  r).image (· ∘ (trans1DPerm k).symm) = sparseBasis1D L d r :=
  imgEq (trans1DPerm k) fun _ hp ↦ comp_trans1D_mem_sparseBasis1D k hp
theorem image_trans1D_signSubbasis_sparseBasis1D {L d r : ℕ} [NeZero L] (k : Fin L) (c : Fin 4) :
  (signSubbasis (sparseBasis1D L d r) c).image (· ∘ (trans1DPerm k).symm) = signSubbasis
  (sparseBasis1D L d r) c := by rw [← signSubbasis_image_comp_equiv, image_trans1D_sparseBasis1D]
/-- 2D periodic lattice translation permutation `(i, j) ↦ (i + k₁, j + k₂)` on `Fin (L * L)`. -/
def trans2DPerm {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) : Perm (Fin (L * L)) := (site2DEquiv
  L).symm.trans (((Equiv.addRight k₁).prodCongr (Equiv.addRight k₂)).trans (site2DEquiv L))
theorem trans2DPerm_apply_site2DEquiv {L : ℕ} [NeZero L] (k₁ k₂ i j : Fin L) : trans2DPerm k₁ k₂
  (site2DEquiv L (i, j)) = site2DEquiv L (i + k₁, j + k₂) := by simp [trans2DPerm]
/-- 2D periodic translation `*`-automorphism on `PauliAlgebra (L * L)`. -/
noncomputable def trans2D {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) : PauliAlgebra (L * L) ≃⋆ₐ[ℂ]
  PauliAlgebra (L * L) := sitePermAut (trans2DPerm k₁ k₂)
theorem trans2D_def {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) : trans2D k₁ k₂ = sitePermAut (trans2DPerm
  k₁ k₂) := (rfl)
@[simp, grind =] theorem trans2D_sigma2D {L : ℕ} [NeZero L] (k₁ k₂ i j : Fin L) (a : PauliAxis) :
  trans2D k₁ k₂ (sigma2D i j a) = sigma2D (i + k₁) (j + k₂) a := by
  rw [sigma2D_def, sigma2D_def, trans2D_def, sitePermAut_sigma, trans2DPerm_apply_site2DEquiv]
theorem trans2D_zero (L : ℕ) [NeZero L] : trans2D (0 : Fin L) 0 = 1 := eqExt fun s _ ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := (site2DEquiv L).surjective s; simp [← sigma2D_def]
theorem trans2D_add {L : ℕ} [NeZero L] (k₁ k₂ m₁ m₂ : Fin L) : trans2D (k₁ + m₁) (k₂ + m₂) =
  trans2D k₁ k₂ * trans2D m₁ m₂ := eqExt fun s _ ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := (site2DEquiv L).surjective s
      simp [← sigma2D_def, add_assoc, add_comm k₁ m₁, add_comm k₂ m₂]
theorem trans2D_symm {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) : (trans2D k₁ k₂).symm = trans2D (-k₁)
  (-k₂) := eqExt fun _ _ ↦ by
      rw [(trans2D k₁ k₂).symm_apply_eq, ← StarAlgEquiv.mul_apply, ← trans2D_add, add_neg_cancel,
        add_neg_cancel, trans2D_zero]; rfl
theorem trans2D_pauliMonomial {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) (p : PauliString (L * L)) :
  trans2D k₁ k₂ (pauliMonomial p) = pauliMonomial (p ∘ (trans2DPerm k₁ k₂).symm) :=
  sitePermAut_pauliMonomial (trans2DPerm k₁ k₂) p
theorem pauliDeg_trans2D {L : ℕ} [NeZero L] (k₁ k₂ : Fin L) (x : PauliAlgebra (L * L)) : pauliDeg
  (trans2D k₁ k₂ x) = pauliDeg x := pauliDeg_sitePermAut (trans2DPerm k₁ k₂) x
private noncomputable def ps2D {L : ℕ} (d₁ d₂ : Fin L) : PauliAlgebra (L * L) :=
  ∑ i : Fin L, ∑ j : Fin L, ∑ a : PauliAxis, sigma2D i j a * sigma2D (i + d₁) (j + d₂) a
private lemma h2E (L : ℕ) [NeZero L] : heisenberg2D L = (1 / 4 : ℂ) • (ps2D 1 0 + ps2D 0 1) := by
  rw [heisenberg2D_def]; congr 1; simp [ps2D, mul_add, sum_add_distrib]
private lemma hJ2E (L : ℕ) [NeZero L] (J₂ : ℝ) : heisenbergJ1J2_2D L J₂ = (1 / 4 : ℂ) • ((ps2D 1 0
  + ps2D 0 1) + (J₂ : ℂ) • (ps2D 1 1 + ps2D 1 (-1))) := by
  rw [heisenbergJ1J2_2D_def]; congr 1; simp [ps2D, mul_add, sum_add_distrib, ← smul_sum,
      sub_eq_add_neg]
private lemma t2S {L} [NeZero L] (k₁ k₂ d₁ d₂ : Fin L) : trans2D k₁ k₂ (ps2D d₁ d₂) = ps2D d₁
  d₂ := by
  rw [ps2D, map_sum]; exact Fintype.sum_equiv (Equiv.addRight k₁) _ _ fun i ↦ by
    rw [map_sum]; exact Fintype.sum_equiv (Equiv.addRight k₂) _ _ fun j ↦ by
      simp [map_sum, map_mul, add_right_comm]
theorem trans2D_heisenberg2D (L : ℕ) [NeZero L] (k₁ k₂ : Fin L) : trans2D k₁ k₂ (heisenberg2D L) =
  heisenberg2D L := by rw [h2E, map_smul, map_add, t2S, t2S]
theorem trans2D_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) (k₁ k₂ : Fin L) : trans2D k₁ k₂
  (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ := by
  rw [hJ2E, map_smul, map_add, map_add, map_smul, map_add, t2S, t2S, t2S, t2S]
private abbrev p2D2 {L : ℕ} [NeZero L] (i j : Fin L) (s t : ℤ) (a b : PauliAxis) :=
  twoSitePauliString (site2DEquiv L (i, j)) (site2DEquiv L (shiftFin i s, shiftFin j t)) a b
private abbrev p2D3 {L : ℕ} [NeZero L] (i j : Fin L) (sh : ℤ × ℤ × ℤ × ℤ) (a b c : PauliAxis) :=
  normalString [(site2DEquiv L (i, j), a), (site2DEquiv L (shiftFin i sh.1, shiftFin j sh.2.1),
      b), (site2DEquiv L (shiftFin i sh.2.2.1, shiftFin j sh.2.2.2), c)]
private abbrev p2D4 {L : ℕ} [NeZero L] (i j : Fin L) (a b c e : PauliAxis) :=
  normalString [(site2DEquiv L (i, j), a), (site2DEquiv L (i + 1, j), b), (site2DEquiv L (i, j +
      1), c), (site2DEquiv L (i + 1, j + 1), e)]
private lemma s2D2 {L : ℕ} [NeZero L] (i j : Fin L) {s t : ℤ} (hs : s ∈ Icc (-4) 4)
  (ht : t ∈ Icc (-4) 4) (a b : PauliAxis) : p2D2 i j s t a b ∈ sparseBasis2D L 2 := by
  simp only [sparseBasis2D_two, mem_union, mem_biUnion, mem_univ, mem_image, true_and]
  exact Or.inr ⟨i, j, s, hs, t, ht, a, b, rfl⟩
private lemma s2D3 {L : ℕ} [NeZero L] (i j : Fin L) {sh : ℤ × ℤ × ℤ × ℤ}
  (hsh : sh ∈ threeBodyShapes) (a b c : PauliAxis) : p2D3 i j sh a b c ∈ sparseBasis2D L 3 := by
  simp only [sparseBasis2D_three, mem_union, mem_biUnion, mem_univ, mem_image, true_and]
  exact Or.inr ⟨i, j, sh, hsh, a, b, c, rfl⟩
private lemma s2D4 {L : ℕ} [NeZero L] (d' : ℕ) (i j : Fin L) (a b c e : PauliAxis) : p2D4 i j a b
  c e ∈ sparseBasis2D L (d' + 4) := by
  simp only [sparseBasis2D_add_four, mem_union, mem_biUnion, mem_univ, mem_image, true_and]
  exact Or.inr ⟨i, j, a, b, c, e, rfl⟩
private lemma map2D {L d} [NeZero L] (F : PauliString (L * L) → PauliString (L * L))
  (h0 : F (fun _ ↦ none) = fun _ ↦ none) (h1 : ∀ i j a, F (singlePauliString (site2DEquiv L (i,
  j)) a) ∈ sparseBasis2D L 1) (h2 : ∀ i j, ∀ s ∈ Icc (-4) 4, ∀ t ∈ Icc (-4) 4, ∀ a b, F (p2D2 i j
  s t a b) ∈ sparseBasis2D L 2) (h3 : ∀ i j, ∀ sh ∈ threeBodyShapes, ∀ a b c, F (p2D3 i j sh a b
  c) ∈ sparseBasis2D L 3) (h4 : ∀ d' i j a b c e, F (p2D4 i j a b c e) ∈ sparseBasis2D L (d' + 4))
  {p} (hp : p ∈ sparseBasis2D L d) : F p ∈ sparseBasis2D L d := by
  have s {k} := sparseBasis2D_mono (L := L) (Nat.le_succ k)
  have p0 {q} (hq : q ∈ sparseBasis2D L 0) : F q ∈ sparseBasis2D L 0 := by
    rw [sparseBasis2D_zero, mem_singleton] at hq ⊢; exact hq ▸ h0
  have p1 {q} (hq : q ∈ sparseBasis2D L 1) : F q ∈ sparseBasis2D L 1 := by
    simp only [sparseBasis2D_one, mem_union, mem_biUnion, mem_univ, mem_image, true_and] at hq
    rcases hq with h | ⟨_, _, _, rfl⟩; exacts [s (p0 h), h1 _ _ _]
  have p2 {q} (hq : q ∈ sparseBasis2D L 2) : F q ∈ sparseBasis2D L 2 := by
    simp only [sparseBasis2D_two, mem_union, mem_biUnion, mem_univ, mem_image, true_and] at hq
    rcases hq with h | ⟨_, _, _, hs, _, ht, _, _, rfl⟩; exacts [s (p1 h), h2 _ _ _ hs _ ht _ _]
  have p3 {q} (hq : q ∈ sparseBasis2D L 3) : F q ∈ sparseBasis2D L 3 := by
    simp only [sparseBasis2D_three, mem_union, mem_biUnion, mem_univ, mem_image, true_and] at hq
    rcases hq with h | ⟨_, _, _, hsh, _, _, _, rfl⟩; exacts [s (p2 h), h3 _ _ _ hsh _ _ _]
  rcases d with _ | _ | _ | _ | d'
  · exact p0 hp
  · exact p1 hp
  · exact p2 hp
  · exact p3 hp
  · simp only [sparseBasis2D_add_four, mem_union, mem_biUnion, mem_univ, mem_image, true_and] at hp
    rcases hp with h | ⟨_, _, _, _, _, _, rfl⟩
    exacts [sparseBasis2D_mono (by omega) (p3 h), h4 _ _ _ _ _ _ _]
theorem comp_trans2D_mem_sparseBasis2D {L d : ℕ} [NeZero L] (k₁ k₂ : Fin L)
  {p : PauliString (L * L)} (hp : p ∈ sparseBasis2D L d) : p ∘ (trans2DPerm k₁ k₂).symm ∈
  sparseBasis2D L d := by
  refine map2D (· ∘ (trans2DPerm k₁ k₂).symm) rfl ?_ ?_ ?_ ?_ hp
  · intro i j a; rw [sComp, trans2DPerm_apply_site2DEquiv]
    exact singlePauliString_mem_sparseBasis2D le_rfl _ _ a
  · intro i j s hs t ht a b; rw [p2D2, twoSitePauliString_def, ← nsMP]
    simpa [p2D2, trans2DPerm_apply_site2DEquiv, shiftFin_def, add_right_comm _ _ k₁,
        add_right_comm _ _ k₂, ← twoSitePauliString_def] using s2D2 (i + k₁) (j + k₂) hs ht a b
  · intro i j sh hsh a b c; rw [← nsMP]; simpa [p2D3, trans2DPerm_apply_site2DEquiv, shiftFin_def,
      add_right_comm _ _ k₁, add_right_comm _ _ k₂] using s2D3 (i + k₁) (j + k₂) hsh a b c
  · intro d' i j a b c e; rw [← nsMP]; simpa [p2D4, trans2DPerm_apply_site2DEquiv, add_right_comm
      _ _ k₁, add_right_comm _ _ k₂] using s2D4 d' (i + k₁) (j + k₂) a b c e
theorem image_trans2D_sparseBasis2D {L d : ℕ} [NeZero L] (k₁ k₂ : Fin L) : (sparseBasis2D L
  d).image (· ∘ (trans2DPerm k₁ k₂).symm) = sparseBasis2D L d :=
  imgEq (trans2DPerm k₁ k₂) fun _ hp ↦ comp_trans2D_mem_sparseBasis2D k₁ k₂ hp
theorem image_trans2D_signSubbasis_sparseBasis2D {L d : ℕ} [NeZero L] (k₁ k₂ : Fin L)
  (c : Fin 4) : (signSubbasis (sparseBasis2D L d) c).image (· ∘ (trans2DPerm k₁ k₂).symm) =
  signSubbasis (sparseBasis2D L d) c := by
  rw [← signSubbasis_image_comp_equiv, image_trans2D_sparseBasis2D]
/-- 1D mirror permutation `i ↦ -i` (`L - i` in 1-based indexing) on `Fin L`. -/
def mirror1DPerm (L : ℕ) : Perm (Fin L) := Equiv.neg (Fin L)
theorem mirror1DPerm_apply {L : ℕ} (i : Fin L) : mirror1DPerm L i = -i := (rfl)
/-- 1D mirror `*`-automorphism `ω : σ_iᵃ ↦ σ_{-i}ᵃ`. -/
noncomputable def mirror1D (L : ℕ) : PauliAlgebra L ≃⋆ₐ[ℂ] PauliAlgebra L :=
  sitePermAut (mirror1DPerm L)
theorem mirror1D_def (L : ℕ) : mirror1D L = sitePermAut (mirror1DPerm L) := (rfl)
@[simp, grind =] theorem mirror1D_sigma {L : ℕ} (i : Fin L) (a : PauliAxis) : mirror1D
  L (sigma i a) = sigma (-i) a := sitePermAut_sigma (mirror1DPerm L) i a
theorem mirror1D_involutive {L : ℕ} (x : PauliAlgebra L) : mirror1D L (mirror1D L x) =
  x := DFunLike.congr_fun (pauliAlgebra_hom_ext (f := (mirror1D L).toStarAlgHom.comp (mirror1D
      L).toStarAlgHom) (g := .id ℂ _) fun _ _ ↦ by simp) x
theorem mirror1D_pauliMonomial {L : ℕ} (p : PauliString L) : mirror1D L (pauliMonomial
  p) = pauliMonomial (fun i ↦ p (-i)) := sitePermAut_pauliMonomial (mirror1DPerm L) p
theorem pauliDeg_mirror1D {L : ℕ} (x : PauliAlgebra L) : pauliDeg (mirror1D L x) =
  pauliDeg x := pauliDeg_sitePermAut (mirror1DPerm L) x
private lemma m1S {L : ℕ} [NeZero L] (m : Fin L) : mirror1D L (∑ i : Fin L, ∑ a : PauliAxis, sigma
  i a * sigma (i + m) a) = ∑ i : Fin L, ∑ a : PauliAxis, sigma i a * sigma (i + m) a :=
  sitePermAut_sum_pair_of_equiv (mirror1DPerm L) (fun i ↦ i) (fun i ↦ i + m) ((Equiv.neg (Fin
      L)).trans (Equiv.addRight (-m))) fun i ↦ Or.inr ⟨by simp [mirror1DPerm_apply],
      by simp [mirror1DPerm_apply, add_comm]⟩
theorem mirror1D_heisenberg1D (L : ℕ) [NeZero L] : mirror1D L (heisenberg1D L) = heisenberg1D L :=
  by rw [heisenberg1D_def, map_smul, m1S 1]
theorem mirror1D_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) : mirror1D L (heisenbergJ1J2_1D L
  J₂) = heisenbergJ1J2_1D L J₂ := by
  simp only [heisenbergJ1J2_1D_def, map_smul, sum_add_distrib, ← smul_sum, map_add, m1S]
theorem comp_mirror1D_mem_sparseBasis1D {L d r : ℕ} [NeZero L] {p : PauliString L}
  (hp : p ∈ sparseBasis1D L d r) : p ∘ (mirror1DPerm L).symm ∈ sparseBasis1D L d r := by
  refine map1D (· ∘ (mirror1DPerm L).symm) ?_ ?_ hp
  · intro j _ i a; rcases Nat.eq_zero_or_pos j with rfl | hj; · exact ⟨0, Fin.elim0,
      by ext s; simp⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin L, m.1 = min j L - 1 := ⟨⟨min j L - 1,
        by have := NeZero.pos L; omega⟩, rfl⟩
    refine ⟨-i - m, fun k ↦ a ⟨m.1 - min k.1 m.1, by omega⟩, funext fun s ↦ ?_⟩; simp only
      [Function.comp_apply, mirror1DPerm, Equiv.neg_symm, Equiv.neg_apply, contigPauliString_def]
    have hsum : s - (-i - m) = m - (-s - i) := by abel
    have hlt := (-s - i).isLt; by_cases hle : (-s - i).val ≤ m.1
    · simp only [hsum, Fin.coe_sub_iff_le.mpr hle, show (-s - i).val < j by omega, show m.1 - (-s
          - i).val < j by omega, ↓reduceDIte]
      exact congrArg (some ∘ a) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_right_iff.mpr fun h ↦ by omega, dite_eq_right_iff.mpr fun h ↦ by
          rw [hsum, Fin.coe_sub_iff_lt.mpr (not_le.mp hle)] at h
          change L + m.1 - (-s - i).val < j at h; omega]
  · intro hd j hj i a b; rw [twoSitePauliString_def, ← nsMP, List.map_cons, List.map_singleton,
    nsP (List.Perm.swap _ _ [])]; simpa [mirror1DPerm_apply, neg_shiftFin, ←
      twoSitePauliString_def, shiftFin_add] using two1D hd hj (shiftFin (-i) (-j)) b a
theorem image_mirror1D_sparseBasis1D (L d r : ℕ) [NeZero L] : (sparseBasis1D L d r).image (· ∘
  (mirror1DPerm L).symm) = sparseBasis1D L d r :=
  imgEq (mirror1DPerm L) fun _ hp ↦ comp_mirror1D_mem_sparseBasis1D hp
theorem image_mirror1D_signSubbasis_sparseBasis1D (L d r : ℕ) [NeZero L] (c : Fin 4) :
  (signSubbasis (sparseBasis1D L d r) c).image (· ∘ (mirror1DPerm L).symm) = signSubbasis
  (sparseBasis1D L d r) c := by rw [← signSubbasis_image_comp_equiv, image_mirror1D_sparseBasis1D]
private def d4R {L : ℕ} : ℕ → Fin L × Fin L → Fin L × Fin L
  | 0, p => p | 1, p => (-p.2, p.1) | 2, p => (-p.1, -p.2) | _, p => (p.2, -p.1)
private def d4F {L : ℕ} : DihedralGroup 4 → Fin L × Fin L → Fin L × Fin L
  | .r k, p => d4R k.val p | .sr k, p => (-(d4R k.val p).1, (d4R k.val p).2)
private lemma d4M {L : ℕ} (g₁ g₂ : DihedralGroup 4) (p : Fin L × Fin L) : d4F (g₁ * g₂) p = d4F g₁
  (d4F g₂ p) := by
  have ha {a b : ℕ} (ha : a < 4) (hb : b < 4) (q : Fin L × Fin L) : d4R ((a + b) % 4) q = d4R a
      (d4R b q) := by interval_cases a <;> interval_cases b <;> simp [d4R]
  have hn {a : ℕ} (ha : a < 4) (q : Fin L × Fin L) : d4R a (-q.1, q.2) = (-(d4R ((4 - a) % 4)
      q).1, (d4R ((4 - a) % 4) q).2) := by interval_cases a <;> simp [d4R]
  have hs : ∀ a b : ZMod 4, (b - a).val = ((4 - a.val) % 4 + b.val) % 4 := by decide
  have hm (a : ZMod 4) := Nat.mod_lt (4 - a.val) (by decide : 0 < 4)
  rcases g₁ with a | a <;> rcases g₂ with b | b <;> simp only [DihedralGroup.r_mul_r,
    DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, d4F] <;>
    first | rw [ZMod.val_add, ha (ZMod.val_lt a) (ZMod.val_lt b)]
          | rw [hs, ha (hm a) (ZMod.val_lt b), hn (ZMod.val_lt a), neg_neg]
          | rw [hs, ha (hm a) (ZMod.val_lt b), hn (ZMod.val_lt a)]
/-- Action of `DihedralGroup 4` on the 2D lattice coordinates `Fin L × Fin L`. -/
def dihedralCoordPerm (L : ℕ) : DihedralGroup 4 →* Perm (Fin L × Fin L) :=
  { toFun := fun g ↦ ⟨d4F g, d4F g⁻¹, fun _ ↦ by rw [← d4M, inv_mul_cancel]; rfl, fun _ ↦
      by rw [← d4M, mul_inv_cancel]; rfl⟩, map_one' := Equiv.ext fun _ ↦ rfl, map_mul' :=
      fun g₁ g₂ ↦ Equiv.ext (d4M g₁ g₂) }
theorem dihedralCoordPerm_r_one {L : ℕ} (i j : Fin L) : dihedralCoordPerm L (.r 1) (i,
  j) = (-j, i) := by simp [dihedralCoordPerm, d4F, show (1 : ZMod 4).val = 1 by decide, d4R]
theorem dihedralCoordPerm_sr_zero {L : ℕ} (i j : Fin L) : dihedralCoordPerm L (.sr 0)
  (i, j) = (-i, j) := by simp [dihedralCoordPerm, d4F, d4R]
/-- Action of `DihedralGroup 4` as site permutations on `Fin (L * L)`. -/
def dihedralSitePerm (L : ℕ) : DihedralGroup 4 →* Perm (Fin (L * L)) :=
  { toFun := fun g ↦ (site2DEquiv L).symm.trans ((dihedralCoordPerm L g).trans (site2DEquiv L)),
      map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp [map_mul]}
@[simp, grind =] theorem dihedralSitePerm_apply_site2DEquiv {L : ℕ}
  (g : DihedralGroup 4) (i j : Fin L) : dihedralSitePerm L g (site2DEquiv L (i, j)) = site2DEquiv
  L (dihedralCoordPerm L g (i, j)) := by simp [dihedralSitePerm]
/-- 2D dihedral `*`-automorphism group action `dihedral2D L g` on `PauliAlgebra (L * L)`. -/
noncomputable def dihedral2D (L : ℕ) (g : DihedralGroup 4) : PauliAlgebra (L * L)
  ≃⋆ₐ[ℂ] PauliAlgebra (L * L) := sitePermAut (dihedralSitePerm L g)
theorem dihedral2D_def (L : ℕ) (g : DihedralGroup 4) : dihedral2D L g = sitePermAut
  (dihedralSitePerm L g) := (rfl)
/-- Group homomorphism `DihedralGroup 4 →* (PauliAlgebra (L * L) ≃⋆ₐ[ℂ] PauliAlgebra (L * L))`. -/
noncomputable def dihedral2DHom (L : ℕ) : DihedralGroup 4 →* (PauliAlgebra (L * L)
  ≃⋆ₐ[ℂ] PauliAlgebra (L * L)) :=
  { toFun := dihedral2D L, map_one' := by simp [dihedral2D, sitePermAut_one], map_mul' :=
      fun _ _ ↦ by simp [dihedral2D, map_mul, sitePermAut_mul]}
@[simp, grind =] theorem dihedral2DHom_apply (L : ℕ) (g : DihedralGroup 4) :
  dihedral2DHom L g = dihedral2D L g := (rfl)
theorem dihedral2D_one (L : ℕ) : dihedral2D L 1 = 1 := (dihedral2DHom L).map_one
theorem dihedral2D_mul (L : ℕ) (g₁ g₂ : DihedralGroup 4) : dihedral2D L (g₁ * g₂) =
  dihedral2D L g₁ * dihedral2D L g₂ := (dihedral2DHom L).map_mul _ _
theorem dihedral2D_r_one_sigma2D {L : ℕ} (i j : Fin L) (a : PauliAxis) : dihedral2D L
  (.r 1) (sigma2D i j a) = sigma2D (-j) i a := by
  simp [dihedral2D, sigma2D_def, dihedralCoordPerm_r_one]
theorem dihedral2D_sr_zero_sigma2D {L : ℕ} (i j : Fin L) (a : PauliAxis) : dihedral2D L
  (.sr 0) (sigma2D i j a) = sigma2D (-i) j a := by
  simp [dihedral2D, sigma2D_def, dihedralCoordPerm_sr_zero]
theorem dihedral2D_pauliMonomial {L : ℕ} (g : DihedralGroup 4)
  (p : PauliString (L * L)) : dihedral2D L g (pauliMonomial p) = pauliMonomial (p ∘
  (dihedralSitePerm L g).symm) := sitePermAut_pauliMonomial (dihedralSitePerm L g) p
theorem pauliDeg_dihedral2D {L : ℕ} (g : DihedralGroup 4) (x : PauliAlgebra (L * L)) :
  pauliDeg (dihedral2D L g x) = pauliDeg x := pauliDeg_sitePermAut (dihedralSitePerm L g) x
private lemma d4I {P : DihedralGroup 4 → Prop} (h1 : P 1) (hr : ∀ g, P g → P (.r 1 * g))
  (hs : ∀ g, P g → P (.sr 0 * g)) (g : DihedralGroup 4) : P g := by
  have hk (k : ZMod 4) : P (.r k) := by
    simpa [ZMod.natCast_zmod_val] using Nat.rec (motive := fun n : ℕ ↦ P (.r n))
        (by simpa using h1) (fun _ ih ↦
        by rw [Nat.cast_succ, add_comm _ 1, ← DihedralGroup.r_mul_r]; exact hr _ ih) k.val
  rcases g with k | k
  { exact hk k }; { rw [show DihedralGroup.sr k = .sr 0 * .r k from by simp]; exact hs _ (hk k) }
private lemma psC {L : ℕ} [NeZero L] (d₁ d₂ : Fin L) : ps2D d₁ d₂ = ps2D (-d₁) (-d₂) :=
  Fintype.sum_equiv (Equiv.addRight d₁) _ _ fun i ↦ Fintype.sum_equiv (Equiv.addRight d₂) _ _
      fun j ↦ by simpa [sigma2D_def, add_neg_cancel_right] using pair_sum_comm _ _
private lemma r1S {L : ℕ} [NeZero L] (d₁ d₂ : Fin L) : dihedral2D L (.r 1) (ps2D d₁ d₂) = ps2D
  (-d₂) d₁ := by
  rw [ps2D]; simp_rw [map_sum]; rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (Fin L)) _ _ fun j ↦ sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, dihedral2D_r_one_sigma2D, add_comm (-d₂), neg_add_rev]
private lemma sr0S {L : ℕ} [NeZero L] (d₁ d₂ : Fin L) : dihedral2D L (.sr 0) (ps2D d₁ d₂) = ps2D
  (-d₁) d₂ := by
  rw [ps2D]; simp_rw [map_sum]; refine Fintype.sum_equiv (Equiv.neg (Fin L)) _ _ fun i ↦ ?_
  simp [map_mul, dihedral2D_sr_zero_sigma2D, add_comm (-d₁), neg_add_rev]
private lemma d4Fx {L : ℕ} {x : PauliAlgebra (L * L)} (hr : dihedral2D L (.r 1) x = x)
  (hs : dihedral2D L (.sr 0) x = x) (g : DihedralGroup 4) : dihedral2D L g x = x :=
  d4I (P := fun h ↦ dihedral2D L h x = x) (by simp [dihedral2D_one]) (fun _ ih ↦
      by rw [dihedral2D_mul, StarAlgEquiv.mul_apply, ih, hr]) (fun _ ih ↦
      by rw [dihedral2D_mul, StarAlgEquiv.mul_apply, ih, hs]) g
theorem dihedral2D_heisenberg2D (L : ℕ) [NeZero L] (g : DihedralGroup 4) : dihedral2D L g
  (heisenberg2D L) = heisenberg2D L := by
  have h10 : ps2D (-1 : Fin L) 0 = ps2D 1 0 := by simpa using (psC (L := L) 1 0).symm
  refine d4Fx ?_ ?_ g <;> rw [h2E, map_smul, map_add]; { rw [r1S, r1S, neg_zero, h10, add_comm] }
  { rw [sr0S, sr0S, neg_zero, h10] }
theorem dihedral2D_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) (g : DihedralGroup 4) :
  dihedral2D L g (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ := by
  have h10 : ps2D (-1 : Fin L) 0 = ps2D 1 0 := by simpa using (psC (L := L) 1 0).symm
  have h1n : ps2D (-1 : Fin L) 1 = ps2D 1 (-1) := by simpa using (psC (L := L) 1 (-1)).symm
  refine d4Fx ?_ ?_ g <;> rw [hJ2E, map_smul, map_add, map_add, map_smul, map_add]
  · simp only [r1S, neg_zero, neg_neg, h10, h1n, add_comm (ps2D 0 1)]; rw [add_comm (ps2D 1 (-1))]
  { simp only [sr0S, neg_zero, h10, h1n, (psC (L := L) 1 1).symm, add_comm (ps2D 1 (-1))] }
private abbrev d4A (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ := if b then (-p.2, p.1) else (-p.1, p.2)
private def d4G (b : Bool) : DihedralGroup 4 := if b then .r 1 else .sr 0
private def d4C {L : ℕ} (b : Bool) (i j : Fin L) : Fin L × Fin L := if b then (-j, i) else (-i, j)
private lemma d4CP {L : ℕ} (b : Bool) (i j : Fin L) : dihedralCoordPerm L (d4G b) (i,
  j) = d4C b i j := by
  cases b <;> simp [d4G, d4C, dihedralCoordPerm_r_one, dihedralCoordPerm_sr_zero]
private lemma d4Sh {L : ℕ} [NeZero L] (b : Bool) (i j : Fin L) (x y : ℤ) : dihedralSitePerm L (d4G
  b) (site2DEquiv L (shiftFin i x, shiftFin j y)) = site2DEquiv L (shiftFin (d4C b i j).1 (d4A b
  (x, y)).1, shiftFin (d4C b i j).2 (d4A b (x, y)).2) := by
  cases b <;> simp [d4G, d4C, d4A, dihedralCoordPerm_r_one, dihedralCoordPerm_sr_zero,
    neg_shiftFin]
private lemma d4SB {L d : ℕ} [NeZero L] (b : Bool) {p : PauliString (L * L)}
  (hp : p ∈ sparseBasis2D L d) : p ∘ (dihedralSitePerm L (d4G b)).symm ∈ sparseBasis2D L d := by
  have hdec : ∀ b : Bool, ∀ sh ∈ threeBodyShapes, ∃ sh' ∈ threeBodyShapes, let u := d4A b (sh.1,
      sh.2.1); let v := d4A b sh.2.2; sh' = (u.1, u.2, v) ∨ (v.1 + sh'.1 = u.1 ∧ v.2 + sh'.2.1 =
      u.2 ∧ v.1 + sh'.2.2.1 = 0 ∧ v.2 + sh'.2.2.2 = 0) := by { rw [threeBodyShapes_def]; decide }
  have ha4 {z : ℤ} (hz : z ∈ Icc (-4) 4) : -z ∈ Icc (-4) 4 := by rw [mem_Icc] at *; omega
  refine map2D (· ∘ (dihedralSitePerm L (d4G b)).symm) rfl ?_ ?_ ?_ ?_ hp
  · intro i j a; rw [sComp, dihedralSitePerm_apply_site2DEquiv, d4CP]
    exact singlePauliString_mem_sparseBasis2D le_rfl _ _ a
  · intro i j s hs t ht a b'; rw [p2D2, twoSitePauliString_def, ← nsMP, List.map_cons,
      List.map_singleton, dihedralSitePerm_apply_site2DEquiv, d4CP, d4Sh]; cases b
    { simpa [p2D2, twoSitePauliString_def, d4C, d4A] using s2D2 (-i) j (ha4 hs) ht a b' }
    { simpa [p2D2, twoSitePauliString_def, d4C, d4A] using s2D2 (-j) i (ha4 ht) hs a b' }
  · intro i j sh hsh a b' c; let q := d4C b i j
    rw [← nsMP, List.map_cons, List.map_cons, List.map_singleton,
        dihedralSitePerm_apply_site2DEquiv, d4CP, d4Sh, d4Sh]
    rcases hdec b sh hsh with ⟨sh', hsh', rfl | ⟨h1, h2, h3, h4⟩⟩
    { simpa [p2D3] using s2D3 q.1 q.2 hsh' a b' c }
    · rw [nsP (List.reverse_perm _).symm]; simpa [p2D3, shiftFin_add, h1, h2, h3, h4] using s2D3
          (shiftFin q.1 (d4A b sh.2.2).1) (shiftFin q.2 (d4A b sh.2.2).2) hsh' c b' a
  · intro d' i j a b' c e; rw [← nsMP]; have p4 {α} (w x y z : α) : [w, x, y, z].Perm
      [x, w, z, y] := (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _)
    simp only [List.map_cons, List.map_nil, dihedralSitePerm_apply_site2DEquiv, d4CP, d4C, show ∀
        k : Fin L, -(k + 1) = -k - 1 from fun _ ↦ by abel]; cases b
    · rw [nsP (p4 _ _ _ _)]; have h := s2D4 d' (-i - 1) j b' a e c; rwa [p2D4, sub_add_cancel]
        at h
    · rw [nsP (((List.Perm.swap _ _ [_]).cons _).trans (p4 _ _ _ _))]
      have h := s2D4 d' (-j - 1) i c a e b'; rwa [p2D4, sub_add_cancel] at h
theorem comp_dihedral2D_mem_sparseBasis2D {L d : ℕ} [NeZero L] (g : DihedralGroup 4)
  {p : PauliString (L * L)} (hp : p ∈ sparseBasis2D L d) : p ∘ (dihedralSitePerm L g).symm ∈
  sparseBasis2D L d := by
  let P h := ∀ q ∈ sparseBasis2D L d, q ∘ (dihedralSitePerm L h).symm ∈ sparseBasis2D L d
  have step (b : Bool) (h) (ih : P h) : P (d4G b * h) := fun q hq ↦ by
    simpa [map_mul, Perm.coe_mul, Function.comp_assoc, ← Perm.inv_def, _root_.mul_inv_rev] using
        d4SB b (ih q hq)
  exact d4I (P := P) (fun _ ↦ by simp [map_one, ← Perm.inv_def]) (step true) (step false) g p hp
theorem image_dihedral2D_sparseBasis2D {L d : ℕ} [NeZero L] (g : DihedralGroup 4) : (sparseBasis2D
  L d).image (· ∘ (dihedralSitePerm L g).symm) = sparseBasis2D L d :=
  imgEq (dihedralSitePerm L g) fun _ hp ↦ comp_dihedral2D_mem_sparseBasis2D g hp
theorem image_dihedral2D_signSubbasis_sparseBasis2D {L d : ℕ} [NeZero L] (g : DihedralGroup 4)
  (c : Fin 4) : (signSubbasis (sparseBasis2D L d) c).image (· ∘ (dihedralSitePerm L g).symm) =
  signSubbasis (sparseBasis2D L d) c := by
  rw [← signSubbasis_image_comp_equiv, image_dihedral2D_sparseBasis2D]
end SiteAndLatticeSymmetries

/-! ### 2. `S_3` Pauli-Axis Permutation and Moment-Replacement Rules -/
section AxisPermutationAndMomentSymmetry
variable {N : ℕ}

/-- Action of an axis permutation `τ : Perm PauliAxis` on a Pauli string `p`. -/
def permPauliString (τ : Perm PauliAxis) (p : PauliString N) : PauliString N :=
  fun i ↦ (p i).map τ
theorem permPauliString_def (τ : Perm PauliAxis) (p : PauliString N) : permPauliString τ p =
  fun i ↦ (p i).map τ := (rfl)
@[simp, grind =] theorem permPauliString_apply (τ : Perm PauliAxis) (p : PauliString N)
  (i : Fin N) : permPauliString τ p i = (p i).map τ := (rfl)
@[simp] theorem permPauliString_none (τ : Perm PauliAxis) : permPauliString τ (fun _ : Fin N ↦
  (none : Option PauliAxis)) = fun _ ↦ none := funext fun _ ↦ rfl
@[simp] theorem permPauliString_one (p : PauliString N) : permPauliString 1 p = p := by
  ext i; simp
theorem permPauliString_mul (τ₁ τ₂ : Perm PauliAxis) (p : PauliString N) : permPauliString (τ₁ *
  τ₂) p = permPauliString τ₁ (permPauliString τ₂ p) := funext fun i ↦ by simp [Option.map_map]
@[simp] theorem permPauliString_symm_self (τ : Perm PauliAxis) (p : PauliString N) :
  permPauliString τ.symm (permPauliString τ p) = p := funext fun i ↦ by simp [Option.map_map]
@[simp] theorem permPauliString_self_symm (τ : Perm PauliAxis) (p : PauliString N) :
  permPauliString τ (permPauliString τ.symm p) = p := funext fun i ↦ by simp [Option.map_map]
theorem pauliStringDeg_permPauliString (τ : Perm PauliAxis) (p : PauliString N) : pauliStringDeg
  (permPauliString τ p) = pauliStringDeg p := by simp [pauliStringDeg_def, pauliStringSupport_def]
private noncomputable def plH (τ : Perm PauliAxis) : PauliAlgebra N →ₗ[ℂ] PauliAlgebra N :=
  (pauliBasis N).constr ℂ fun p ↦ pauliMonomial (permPauliString τ p)
/-- Linear automorphism `permLinEquiv τ` of `PauliAlgebra N` permuting axes `x, y, z`. -/
noncomputable def permLinEquiv (τ : Perm PauliAxis) : PauliAlgebra N ≃ₗ[ℂ] PauliAlgebra N :=
  LinearEquiv.ofLinearMap (plH τ) (plH τ.symm) ((pauliBasis N).ext fun p ↦
      by simp [plH, ← pauliBasis_apply]) ((pauliBasis N).ext fun p ↦
      by simp [plH, ← pauliBasis_apply])
@[simp, grind =] theorem permLinEquiv_pauliMonomial (τ : Perm PauliAxis) (p : PauliString N) :
  permLinEquiv τ (pauliMonomial p) = pauliMonomial (permPauliString τ p) := by
  change (plH τ) (pauliMonomial p) = _
  rw [← pauliBasis_apply N p, plH, Module.Basis.constr_basis]
@[simp] theorem permLinEquiv_one (τ : Perm PauliAxis) : permLinEquiv τ (1 : PauliAlgebra N) =
  1 := by rw [← pauliMonomial_none, permLinEquiv_pauliMonomial, permPauliString_none]
private lemma pSing (τ : Perm PauliAxis) (i : Fin N) (a : PauliAxis) : permPauliString τ
  (singlePauliString i a) = singlePauliString i (τ a) := funext fun s ↦ by
      by_cases h : s = i <;> simp [singlePauliString_def, h]
@[simp, grind =] theorem permLinEquiv_sigma (τ : Perm PauliAxis) (i : Fin N) (a : PauliAxis) :
  permLinEquiv τ (sigma i a) = sigma i (τ a) := by
  rw [← pauliMonomial_single, ← singlePauliString_def, permLinEquiv_pauliMonomial, pSing,
      singlePauliString_def, pauliMonomial_single]
theorem permLinEquiv_star (τ : Perm PauliAxis) (x : PauliAlgebra N) : permLinEquiv τ (star x) =
  star (permLinEquiv τ x) := by
  rw [eq_sum_pauliCoeff x]; simp [star_sum, map_sum, star_smul, star_pauliMonomial]
theorem permLinEquiv_one_perm (x : PauliAlgebra N) : permLinEquiv 1 x = x := by
  rw [eq_sum_pauliCoeff x]; simp
theorem permLinEquiv_mul (τ₁ τ₂ : Perm PauliAxis) (x : PauliAlgebra N) : permLinEquiv (τ₁ * τ₂) x
  = permLinEquiv τ₁ (permLinEquiv τ₂ x) := by rw [eq_sum_pauliCoeff x]; simp [permPauliString_mul]
theorem permLinEquiv_symm (τ : Perm PauliAxis) : (permLinEquiv (N := N) τ).symm = permLinEquiv
  τ.symm := LinearEquiv.ext fun x ↦ (permLinEquiv τ).symm_apply_eq.mpr
      (by rw [← permLinEquiv_mul, ← Perm.inv_def, mul_inv_cancel, permLinEquiv_one_perm])
theorem pauliCoeff_permLinEquiv (τ : Perm PauliAxis) (p : PauliString N) (f : PauliAlgebra N) :
  pauliCoeff p (permLinEquiv τ f) = pauliCoeff (permPauliString τ.symm p) f := by
  conv_lhs => rw [eq_sum_pauliCoeff f, map_sum]
  simp [show ∀ q, permPauliString τ q = p ↔ q = permPauliString τ.symm p from fun _ ↦ ⟨fun h ↦ h ▸
      (permPauliString_symm_self τ _).symm, fun h ↦ h ▸ permPauliString_self_symm τ _⟩]
theorem pauliDeg_permLinEquiv (τ : Perm PauliAxis) (f : PauliAlgebra N) : pauliDeg (permLinEquiv τ
  f) = pauliDeg f := degPerm f (permLinEquiv τ f) ⟨permPauliString τ, permPauliString τ.symm,
      permPauliString_symm_self τ, permPauliString_self_symm τ⟩ (pauliStringDeg_permPauliString τ)
      (fun p ↦ pauliCoeff_permLinEquiv τ p f)
theorem permLinEquiv_pair_sum (τ : Perm PauliAxis) (i j : Fin N) : permLinEquiv τ (∑ a :
  PauliAxis, sigma i a * sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a := by
  by_cases hij : i = j
  · subst hij; rw [sum_congr rfl fun a _ ↦ sigma_sq i a, sum_const, card_univ, card_pauliAxis,
        map_nsmul, permLinEquiv_one]
  · let f (a : PauliAxis) (s : Fin N) := if s = i then some a else if s = j then some a else none
    have h (a) : permPauliString τ (f a) = f (τ a) := funext fun s ↦
        by simp only [f, permPauliString_apply]; split_ifs <;> rfl
    simp_rw [sigma_mul_sigma_of_ne hij, map_sum, permLinEquiv_pauliMonomial]
    simp only [f] at h; simp_rw [h]; exact Equiv.sum_comp τ fun a ↦ pauliMonomial (f a)
theorem permLinEquiv_heisenberg1D (τ : Perm PauliAxis) (L : ℕ) [NeZero L] : permLinEquiv τ
  (heisenberg1D L) = heisenberg1D L := map_heisenberg1D_of_sum _ (permLinEquiv_pair_sum τ)
theorem permLinEquiv_heisenbergJ1J2_1D (τ : Perm PauliAxis) (L : ℕ) [NeZero L] (J₂ : ℝ) :
  permLinEquiv τ (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (permLinEquiv_pair_sum τ)
theorem permLinEquiv_heisenberg2D (τ : Perm PauliAxis) (L : ℕ) [NeZero L] : permLinEquiv τ
  (heisenberg2D L) = heisenberg2D L := map_heisenberg2D_of_sum _ (permLinEquiv_pair_sum τ)
theorem permLinEquiv_heisenbergJ1J2_2D (τ : Perm PauliAxis) (L : ℕ) [NeZero L] (J₂ : ℝ) :
  permLinEquiv τ (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (permLinEquiv_pair_sum τ)
private lemma moMap (τ : Perm PauliAxis) (u v : Option PauliAxis) : (mulOptionPauli (u.map τ)
  (v.map τ)).2 = (mulOptionPauli u v).2.map τ := by rw [mpEq, mpEq]; revert τ u v; decide
theorem permPauliString_normalString (τ : Perm PauliAxis) (w : List (PauliGen N)) :
  permPauliString τ (normalString w) = normalString (w.map fun g ↦ (g.1, τ g.2)) :=
  List.rec (by simp [normalString_def]) (fun ⟨i, a⟩ _ ih ↦ by
      simp only [List.map_cons, normalString_def, reduceWord_cons] at ih ⊢
      funext s; simp only [permPauliString_apply, mulPauliString_snd_apply, ← ih]
      rw [← pSing τ i a]; exact (moMap τ _ _).symm) w
theorem permPauliString_mem_sparseBasis1D {L d r : ℕ} [NeZero L] (τ : Perm PauliAxis)
  {p : PauliString L} (hp : p ∈ sparseBasis1D L d r) : permPauliString τ p ∈ sparseBasis1D L d
  r := map1D (permPauliString τ) (fun _ _ i a ↦ ⟨i, τ ∘ a, funext fun s ↦
      by simp only [permPauliString_apply, contigPauliString_def]; split_ifs <;> rfl⟩) (fun hd j
    hj i a b ↦ by
      rw [twoSitePauliString_def, permPauliString_normalString]
      simpa [← twoSitePauliString_def] using two1D hd hj i (τ a) (τ b)) hp
theorem permPauliString_mem_sparseBasis2D {L d : ℕ} [NeZero L] (τ : Perm PauliAxis)
  {p : PauliString (L * L)} (hp : p ∈ sparseBasis2D L d) : permPauliString τ p ∈ sparseBasis2D L
  d := by
  refine map2D (permPauliString τ) (permPauliString_none τ) ?_ ?_ ?_ ?_ hp
  { intro i j a; rw [pSing]; exact singlePauliString_mem_sparseBasis2D le_rfl i j (τ a) }
  · intro i j s hs t ht a b; rw [p2D2, twoSitePauliString_def, permPauliString_normalString,
      List.map_cons, List.map_singleton, ← twoSitePauliString_def]; exact s2D2 i j hs ht _ _
  { intro i j sh hsh a b c; rw [permPauliString_normalString]; exact s2D3 i j hsh _ _ _ }
  { intro d' i j a b c e; rw [permPauliString_normalString]; exact s2D4 d' i j _ _ _ _ }
private def sw : Perm PauliAxis := Equiv.swap .x .y
private def cy : Perm PauliAxis := sw * Equiv.swap .y .z
private lemma plM (τ : Perm PauliAxis) (f g : PauliAlgebra N) : permLinEquiv τ (f * g) = if
  Perm.sign τ = 1 then permLinEquiv τ f * permLinEquiv τ g else permLinEquiv τ g * permLinEquiv τ
  f := by
  have hsg : Perm.sign sw = -1 ∧ Perm.sign cy = 1 := ⟨Perm.sign_swap (by decide),
      by simp [cy, sw, Perm.sign_mul]⟩
  have h1 : ∀ u v, (mulOptionPauli (u.map τ) (v.map τ)).1 = (if Perm.sign τ = 1 then
      mulOptionPauli u v else mulOptionPauli v u).1 := by
    have hc : τ = 1 ∨ τ = cy ∨ τ = cy * cy ∨ τ = sw ∨ τ = cy * sw ∨ τ = cy * (cy * sw) := by
      revert τ; decide
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Perm.sign_one, Perm.sign_mul, hsg, mul_one, mul_neg,
        show (-1 : ℤˣ) ≠ 1 by decide, ite_true, ite_false, mpEq] <;> decide
  have h2 : ∀ u v, (mulOptionPauli u v).2 = (mulOptionPauli v u).2 := by simp only [mpEq]; decide
  rw [eq_sum_pauliCoeff f, eq_sum_pauliCoeff g]
  split_ifs with hs <;> simp only [sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    pauliMonomial_mul_pauliMonomial, permLinEquiv_pauliMonomial, stringProdCoeff_def,
    stringProdMonomial_def, mulPauliString_def, permPauliString_def, h1, hs, ite_true, ite_false,
    moMap]
  · exact sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
        rw [mul_comm (pauliCoeff _ f)]; congr 3; funext i; exact congrArg (Option.map τ) (h2 _ _))
theorem permLinEquiv_mul_of_sign_one {τ : Perm PauliAxis} (hτ : Perm.sign τ = 1) (f g :
  PauliAlgebra N) : permLinEquiv τ (f * g) = permLinEquiv τ f * permLinEquiv τ g := by
  rw [plM, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
theorem permLinEquiv_mul_of_sign_neg_one {τ : Perm PauliAxis} (hτ : Perm.sign τ = -1) (f g :
  PauliAlgebra N) : permLinEquiv τ (f * g) = permLinEquiv τ g * permLinEquiv τ f := by
  rw [plM, ite_eq_right_iff.mpr fun h ↦ by simp [h] at hτ]
/-- Every axis permutation `τ : Perm PauliAxis` preserves sums of Hermitian squares. -/
theorem isSumOfHermitianSquares_permLinEquiv (τ : Perm PauliAxis) {f : PauliAlgebra N}
  (hf : IsSumOfHermitianSquares f) : IsSumOfHermitianSquares (permLinEquiv τ f) := by
  obtain ⟨t, g, rfl⟩ := (StarAlgebra.isSumOfHermitianSquares_iff f).mp hf
  rw [map_sum]; refine IsSumOfHermitianSquares.sum univ fun k _ ↦ ?_
  rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs
  · rw [permLinEquiv_mul_of_sign_one hs, permLinEquiv_star]
    exact StarAlgebra.isSumOfHermitianSquares_star_mul_self _
  · simpa [permLinEquiv_mul_of_sign_neg_one hs, permLinEquiv_star] using
        StarAlgebra.isSumOfHermitianSquares_star_mul_self (star (permLinEquiv τ (g k)))
theorem isNonneg_permLinEquiv (τ : Perm PauliAxis) {f : PauliAlgebra N} : IsNonneg (permLinEquiv τ
  f) ↔ IsNonneg f := by
  simp only [isNonneg_iff_isSumOfHermitianSquares]
  exact ⟨fun h ↦ by
      simpa [← permLinEquiv_mul, ← Perm.inv_def, permLinEquiv_one_perm] using
      isSumOfHermitianSquares_permLinEquiv τ.symm h, isSumOfHermitianSquares_permLinEquiv τ⟩
/-- Moment matrix `M_B(ℓ)` indexed by a finite Pauli-string basis `B : Finset (PauliString N)`. -/
noncomputable def momentMatrixOn (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
  Matrix B B ℂ := Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1)
theorem momentMatrixOn_def (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
  momentMatrixOn B ℓ = Matrix.of fun v w ↦ ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) :=
  (rfl)
@[simp, grind =] theorem momentMatrixOn_apply (B : Finset (PauliString N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : B) : momentMatrixOn B ℓ v w = ℓ (star (pauliMonomial v.1) *
  pauliMonomial w.1) := (rfl)
private noncomputable def sEq {α : Type*} {B : Finset α} (f : α → α)
  (hf_inj : Function.Injective f) (hf_mem : ∀ p ∈ B, f p ∈ B) : B ≃ B := Equiv.ofBijective (fun
  v : B ↦ (⟨f v.1, hf_mem v.1 v.2⟩ : B)) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _
  _ h ↦ Subtype.ext (hf_inj (Subtype.ext_iff.mp h)), rfl⟩)
private noncomputable def psEq {B : Finset (PauliString N)} (τ : Perm PauliAxis)
  (hB : ∀ p ∈ B, permPauliString τ p ∈ B) : B ≃ B :=
  sEq (permPauliString τ) (fun _ _ h ↦ by simpa using congrArg (permPauliString τ.symm) h) hB
private lemma psdE {B₁ B₂ : Finset (PauliString N)} (ℓ₁ ℓ₂ : PauliAlgebra N →ₗ[ℂ] ℂ) (e : B₁ ≃ B₂)
  (h : ∀ v w : B₁, ℓ₁ (star (pauliMonomial v.1) * pauliMonomial w.1) = ℓ₂ (star (pauliMonomial (e
  v).1) * pauliMonomial (e w).1)) : (momentMatrixOn B₁ ℓ₁).PosSemidef ↔ (momentMatrixOn B₂
  ℓ₂).PosSemidef := by
  rw [show momentMatrixOn B₁ ℓ₁ = (momentMatrixOn B₂ ℓ₂).submatrix e e from Matrix.ext h,
      posSemidef_submatrix_equiv]
theorem posSemidef_momentMatrixOn_sitePermAut {B : Finset (PauliString N)} (π : Perm (Fin N))
  (hB : ∀ p ∈ B, p ∘ π.symm ∈ B) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (momentMatrixOn B (ℓ.comp
  (sitePermAut π).toStarAlgHom.toAlgHom.toLinearMap)).PosSemidef ↔ (momentMatrixOn B
  ℓ).PosSemidef := psdE _ ℓ (sEq (· ∘ π.symm) (fun _ _ h ↦ funext fun i ↦
  by simpa using congrFun h (π i)) hB) fun _ _ ↦ by simp [map_mul, sitePermAut_pauliMonomial, sEq]
theorem momentMatrixOn_permLinEquiv_of_sign_one {B : Finset (PauliString N)} {τ : Perm PauliAxis}
  (hτ : Perm.sign τ = 1) (hB : ∀ p ∈ B, permPauliString τ p ∈ B) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : ∃
  e : B ≃ B, momentMatrixOn B (ℓ.comp (permLinEquiv τ).toLinearMap) = (momentMatrixOn B
  ℓ).submatrix e e := ⟨psEq τ hB, Matrix.ext fun _ _ ↦
      by simp [momentMatrixOn_apply, permLinEquiv_mul_of_sign_one hτ, psEq, sEq]⟩
theorem momentMatrixOn_permLinEquiv_of_sign_neg_one {B : Finset (PauliString N)}
  {τ : Perm PauliAxis} (hτ : Perm.sign τ = -1) (hB : ∀ p ∈ B, permPauliString τ p ∈ B)
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : ∃ e : B ≃ B, momentMatrixOn B (ℓ.comp (permLinEquiv
  τ).toLinearMap) = (momentMatrixOn B ℓ)ᵀ.submatrix e e := ⟨psEq τ hB, Matrix.ext fun _ _ ↦
      by simp [momentMatrixOn_apply, permLinEquiv_mul_of_sign_neg_one hτ, psEq, sEq]⟩
theorem posSemidef_momentMatrixOn_permLinEquiv {B : Finset (PauliString N)} (τ : Perm PauliAxis)
  (hB : ∀ p ∈ B, permPauliString τ p ∈ B) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : (momentMatrixOn B (ℓ.comp
  (permLinEquiv τ).toLinearMap)).PosSemidef ↔ (momentMatrixOn B ℓ).PosSemidef := by
  rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs
  · rw [(momentMatrixOn_permLinEquiv_of_sign_one hs hB ℓ).choose_spec, posSemidef_submatrix_equiv]
  · rw [(momentMatrixOn_permLinEquiv_of_sign_neg_one hs hB ℓ).choose_spec,
        posSemidef_submatrix_equiv, posSemidef_transpose_iff]
/-- `S_3`-averaged linear functional `ℓ̃(f) = (1/6) ∑_{τ ∈ S_3} ℓ(τ(f))`. -/
noncomputable def permAvgFunctional (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  (1 / 6 : ℂ) • ∑ τ : Perm PauliAxis, ℓ.comp (permLinEquiv τ).toLinearMap
theorem permAvgFunctional_def (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : permAvgFunctional ℓ = (1 / 6 : ℂ) • ∑
  τ : Perm PauliAxis, ℓ.comp (permLinEquiv τ).toLinearMap := (rfl)
@[simp, grind =] theorem permAvgFunctional_apply (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
  (f : PauliAlgebra N) : permAvgFunctional ℓ f = (1 / 6 : ℂ) * ∑ τ : Perm PauliAxis, ℓ
  (permLinEquiv τ f) := by simp [permAvgFunctional_def]
theorem permAvgFunctional_comp_eq (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (τ₀ : Perm PauliAxis)
  (f : PauliAlgebra N) : permAvgFunctional ℓ (permLinEquiv τ₀ f) = permAvgFunctional ℓ f := by
  simp only [permAvgFunctional_apply]; congr 1; simp_rw [← permLinEquiv_mul]
  exact Equiv.sum_comp (Equiv.mulRight τ₀) fun τ ↦ ℓ (permLinEquiv τ f)
theorem permAvgFunctional_eq_of_fixed (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N}
  (hH : ∀ τ : Perm PauliAxis, permLinEquiv τ H = H) : permAvgFunctional ℓ H = ℓ H := by
  rw [permAvgFunctional_apply]; simp [hH, show Fintype.card (Perm PauliAxis) = 6 by decide]
theorem permAvgFunctional_one {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1) : permAvgFunctional ℓ 1
  = 1 := (permAvgFunctional_eq_of_fixed ℓ fun _ ↦ permLinEquiv_one _).trans h1
theorem permAvgFunctional_star {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hstar : ∀ x, ℓ (star x) = star (ℓ x))
  (x : PauliAlgebra N) : permAvgFunctional ℓ (star x) = star (permAvgFunctional ℓ x) := by
  simp [permAvgFunctional_apply, permLinEquiv_star, hstar, star_sum]
theorem isState_permAvgFunctional_of_invariant {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1) (hinv :
  ∀ g : PauliAlgebra N, IsSumOfHermitianSquares g → (∀ τ : Perm PauliAxis, permLinEquiv τ g = g) →
  0 ≤ ℓ g) : IsState (permAvgFunctional ℓ) := by
  refine (StarAlgebra.isState_iff_forall_isSumOfHermitianSquares_nonneg _).mpr
    ⟨permAvgFunctional_one h1, fun a ha ↦ ?_⟩
  rw [permAvgFunctional_apply, show (1 / 6 : ℂ) = ofReal (1 / 6) by norm_num, ← map_sum]
  exact mul_nonneg (zero_le_real.mpr (by norm_num)) (hinv _ (IsSumOfHermitianSquares.sum univ
    fun τ _ ↦ isSumOfHermitianSquares_permLinEquiv τ ha) fun τ₀ ↦ by
      simp_rw [map_sum, ← permLinEquiv_mul]
      exact Equiv.sum_comp (Equiv.mulLeft τ₀) fun τ ↦ permLinEquiv τ a)
theorem isState_permAvgFunctional {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsState ℓ) : IsState
  (permAvgFunctional ℓ) := isState_permAvgFunctional_of_invariant hℓ.map_one fun _ hg _ ↦
      hℓ.apply_nonneg_of_isSumOfHermitianSquares hg
theorem posSemidef_momentMatrixOn_permAvgFunctional {B : Finset (PauliString N)} (hB : ∀ τ : Perm
  PauliAxis, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
  (hM : (momentMatrixOn B ℓ).PosSemidef) : (momentMatrixOn B (permAvgFunctional
  ℓ)).PosSemidef := by
  convert (posSemidef_sum univ fun τ _ ↦ (posSemidef_momentMatrixOn_permLinEquiv τ (hB τ) ℓ).mpr
      hM).smul (by norm_num : (0 : ℝ) ≤ 1 / 6)
  ext; simp [momentMatrixOn_apply, permAvgFunctional_apply, real_smul, Matrix.sum_apply]
/-- Under `S_3`-invariance, blocks `signSubbasis B 1, 2, 3` (`B^{(2..4)}`) agree. -/
theorem posSemidef_signSubbasis_one_iff_two_three {B : Finset (PauliString N)} (hB : ∀ τ : Perm
  PauliAxis, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
  (hℓ : ∀ τ x, ℓ (permLinEquiv τ x) = ℓ x) : ((momentMatrixOn (signSubbasis B 1) ℓ).PosSemidef ↔
  (momentMatrixOn (signSubbasis B 2) ℓ).PosSemidef) ∧ ((momentMatrixOn (signSubbasis B 2)
  ℓ).PosSemidef ↔ (momentMatrixOn (signSubbasis B 3) ℓ).PosSemidef) := by
  have cySig (p : PauliString N) : modelSignSig (permPauliString cy p) = ((modelSignSig p).2.2,
      (modelSignSig p).1, (modelSignSig p).2.1) := by
    simp only [modelSignSig_def, stringSign_def, permPauliString_apply, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> refine prod_congr rfl fun i _ ↦ ?_ <;>
      cases p i with
      | none => simp
      | some a => cases a <;>
          simp only [Option.map_some, Option.elim_some, sXY_def, sYZ_def, sZX_def] <;> decide
  have psdC {c₁ c₂ : Fin 4} (hc : ∀ p, modelSignClass p = c₁ → modelSignClass (permPauliString cy
      p) = c₂) (hc' : ∀ p, modelSignClass p = c₂ → modelSignClass (permPauliString cy.symm p) =
      c₁) := psdE ℓ ℓ ⟨fun v ↦ ⟨_, mem_signSubbasis.mpr ⟨hB _ _ (mem_signSubbasis.mp v.2).1, hc _
      (mem_signSubbasis.mp v.2).2⟩⟩, fun v ↦ ⟨_, mem_signSubbasis.mpr ⟨hB _ _ (mem_signSubbasis.mp
      v.2).1, hc' _ (mem_signSubbasis.mp v.2).2⟩⟩, fun _ ↦ Subtype.ext (permPauliString_symm_self
      _ _), fun _ ↦ Subtype.ext (permPauliString_self_symm _ _)⟩ fun _ _ ↦ by
    rw [← hℓ cy, permLinEquiv_mul_of_sign_one (by simp [cy, sw, Perm.sign_mul])]; simp
  refine ⟨psdC ?_ ?_, psdC ?_ ?_⟩ <;> intro p hp <;> simp only [modelSignClass_eq_one_iff,
      modelSignClass_eq_two_iff, modelSignClass_eq_three_iff, show cy.symm = cy * cy by decide,
      permPauliString_mul, cySig] at hp ⊢ <;> simp [hp]
/-- Averaging a linear functional over a finite family of site permutations. -/
noncomputable def siteGroupAvg {κ : Type*} [Fintype κ] (π : κ → Perm (Fin N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  ((Fintype.card κ : ℂ)⁻¹) • ∑ k : κ, ℓ.comp (sitePermAut (π k)).toStarAlgHom.toAlgHom.toLinearMap
theorem siteGroupAvg_def {κ : Type*} [Fintype κ] (π : κ → Perm (Fin N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : siteGroupAvg π ℓ = ((Fintype.card κ : ℂ)⁻¹) • ∑ k : κ, ℓ.comp
  (sitePermAut (π k)).toStarAlgHom.toAlgHom.toLinearMap := (rfl)
@[simp, grind =] theorem siteGroupAvg_apply {κ : Type*} [Fintype κ] (π : κ → Perm (Fin N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (x : PauliAlgebra N) : siteGroupAvg π ℓ x = ((Fintype.card κ :
  ℂ)⁻¹) * ∑ k : κ, ℓ (sitePermAut (π k) x) := by simp [siteGroupAvg_def]
theorem siteGroupAvg_eq_of_fixed {κ : Type*} [Fintype κ] [Nonempty κ] (π : κ → Perm (Fin N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N} (hH : ∀ k : κ, sitePermAut (π k) H = H) :
  siteGroupAvg π ℓ H = ℓ H := by
  simp only [siteGroupAvg_apply, hH, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
theorem siteGroupAvg_one {κ : Type*} [Fintype κ] [Nonempty κ] (π : κ → Perm (Fin N))
  {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1) : siteGroupAvg π ℓ 1 = 1 :=
  (siteGroupAvg_eq_of_fixed π ℓ fun _ ↦ map_one _).trans h1
theorem siteGroupAvg_star {κ : Type*} [Fintype κ] (π : κ → Perm (Fin N))
  {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hstar : ∀ x, ℓ (star x) = star (ℓ x)) (x : PauliAlgebra N) :
  siteGroupAvg π ℓ (star x) = star (siteGroupAvg π ℓ x) := by
  simp only [siteGroupAvg_apply, map_star, hstar, star_mul', star_inv₀, star_natCast, star_sum]
theorem isState_siteGroupAvg {κ : Type*} [Fintype κ] [Nonempty κ] (π : κ → Perm (Fin N))
  {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsState ℓ) : IsState (siteGroupAvg π ℓ) :=
  (StarAlgebra.isState_iff_forall_isSumOfHermitianSquares_nonneg _).mpr ⟨siteGroupAvg_one π
    hℓ.map_one, fun a ha ↦ by
      rw [siteGroupAvg_apply, ← ofReal_natCast, ← ofReal_inv]; exact mul_nonneg (zero_le_real.mpr
        (inv_nonneg.mpr (Nat.cast_nonneg _))) (sum_nonneg fun k _ ↦
        hℓ.apply_nonneg_of_isSumOfHermitianSquares (ha.map (sitePermAut (π k)).toStarAlgHom))⟩
theorem posSemidef_momentMatrixOn_siteGroupAvg {κ : Type*} [Fintype κ]
  {B : Finset (PauliString N)} (π : κ → Perm (Fin N)) (hB : ∀ k : κ, ∀ p ∈ B, p ∘ (π k).symm ∈ B)
  {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hM : (momentMatrixOn B ℓ).PosSemidef) : (momentMatrixOn B
  (siteGroupAvg π ℓ)).PosSemidef := by
  rw [show momentMatrixOn B (siteGroupAvg π ℓ) = ((Fintype.card κ : ℝ)⁻¹ : ℝ) • ∑ k : κ,
    momentMatrixOn B (ℓ.comp (sitePermAut (π k)).toStarAlgHom.toAlgHom.toLinearMap) by
      ext; simp [momentMatrixOn_apply, siteGroupAvg_apply, real_smul, Matrix.sum_apply, map_mul]]
  exact (posSemidef_sum univ fun k _ ↦ (posSemidef_momentMatrixOn_sitePermAut (π k) (hB k) ℓ).mpr
      hM).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
private lemma avgEq {κ : Type*} [Fintype κ] (π : κ → Perm (Fin N)) (π₀ : Perm (Fin N)) (e : κ ≃ κ)
  (he : ∀ k, π k * π₀ = π (e k)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (x : PauliAlgebra N) : siteGroupAvg
  π ℓ (sitePermAut π₀ x) = siteGroupAvg π ℓ x := by
  simp only [siteGroupAvg_apply]; congr 1
  simp_rw [show ∀ k, sitePermAut (π k) (sitePermAut π₀ x) = sitePermAut (π (e k)) x from fun k ↦
      by rw [← StarAlgEquiv.mul_apply, ← sitePermAut_mul, he]]
  exact Equiv.sum_comp e fun k ↦ ℓ (sitePermAut (π k) x)
theorem siteGroupAvg_comp_eq_of_group {G : Type*} [Group G] [Fintype G] (π : G →* Perm (Fin N))
  (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (g₀ : G) (x : PauliAlgebra N) : siteGroupAvg π ℓ (sitePermAut (π
  g₀) x) = siteGroupAvg π ℓ x :=
  avgEq π (π g₀) (Equiv.mulRight g₀) (fun g ↦ (map_mul π g g₀).symm) ℓ x
private lemma momAvg {M : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ] (π : κ → Perm (Fin M))
  {B : Finset (PauliString M)} {ℓ : PauliAlgebra M →ₗ[ℂ] ℂ} {H₁ : PauliAlgebra M}
  {H₂ : ℝ → PauliAlgebra M} (hM : (momentMatrixOn B ℓ).PosSemidef) (h1 : ℓ 1 = 1)
  (hB : ∀ k, ∀ p ∈ B, p ∘ (π k).symm ∈ B) (h₁ : ∀ k, sitePermAut (π k) H₁ = H₁)
  (h₂ : ∀ J₂ k, sitePermAut (π k) (H₂ J₂) = H₂ J₂) {P : Prop} (hP : P) : (momentMatrixOn B
  (siteGroupAvg π ℓ)).PosSemidef ∧ siteGroupAvg π ℓ 1 = 1 ∧ siteGroupAvg π ℓ H₁ = ℓ H₁ ∧ (∀ J₂,
  siteGroupAvg π ℓ (H₂ J₂) = ℓ (H₂ J₂)) ∧ P :=
  ⟨posSemidef_momentMatrixOn_siteGroupAvg π hB hM, siteGroupAvg_one π h1, siteGroupAvg_eq_of_fixed
      π ℓ h₁, fun J₂ ↦ siteGroupAvg_eq_of_fixed π ℓ (h₂ J₂), hP⟩
/-- Moment replacement rule for 1D lattice translation symmetry. -/
theorem trans1D_moment_avg {L d r : ℕ} [NeZero L] {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hM :
    (momentMatrixOn (sparseBasis1D L d r) ℓ).PosSemidef) (h1 : ℓ 1 = 1) :
    let ℓ' := siteGroupAvg (trans1DPerm (L := L)) ℓ
    (momentMatrixOn (sparseBasis1D L d r) ℓ').PosSemidef ∧ ℓ' 1 = 1 ∧ ℓ' (heisenberg1D L) = ℓ
    (heisenberg1D L) ∧ (∀ J₂ : ℝ, ℓ' (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂)) ∧ (∀
    (k : Fin L) (x : PauliAlgebra L), ℓ' (trans1D k x) = ℓ' x) := momAvg (trans1DPerm (L := L)) hM
    h1 (fun k _ ↦ comp_trans1D_mem_sparseBasis1D k) (trans1D_heisenberg1D L)
    (trans1D_heisenbergJ1J2_1D L) fun k x ↦ avgEq _ (trans1DPerm k) (Equiv.addRight k) (fun j ↦
    Equiv.ext fun _ ↦ by simp [trans1DPerm_apply, add_assoc, add_comm j k]) ℓ x
/-- Moment replacement rule for 2D lattice translation symmetry. -/
theorem trans2D_moment_avg {L d : ℕ} [NeZero L] {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hM : (momentMatrixOn (sparseBasis2D L d) ℓ).PosSemidef) (h1 : ℓ 1 = 1) :
    let ℓ' := siteGroupAvg (fun p : Fin L × Fin L ↦ trans2DPerm p.1 p.2) ℓ
    (momentMatrixOn (sparseBasis2D L d) ℓ').PosSemidef ∧ ℓ' 1 = 1 ∧ ℓ' (heisenberg2D L) = ℓ
    (heisenberg2D L) ∧ (∀ J₂ : ℝ, ℓ' (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂)) ∧ (∀
    (k₁ k₂ : Fin L) (x : PauliAlgebra (L * L)), ℓ' (trans2D k₁ k₂ x) = ℓ' x) :=
  momAvg (fun p : Fin L × Fin L ↦ trans2DPerm p.1 p.2) hM h1 (fun p _ ↦
      comp_trans2D_mem_sparseBasis2D p.1 p.2) (fun p ↦ trans2D_heisenberg2D L p.1 p.2) (fun J₂ p ↦
      trans2D_heisenbergJ1J2_2D L J₂ p.1 p.2) fun k₁ k₂ x ↦ avgEq _ (trans2DPerm k₁ k₂)
    ((Equiv.addRight k₁).prodCongr (Equiv.addRight k₂)) (fun p ↦ Equiv.ext fun s ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := (site2DEquiv L).surjective s
      simp [trans2DPerm_apply_site2DEquiv, add_assoc, add_comm p.1 k₁, add_comm p.2 k₂]) ℓ x
/-- Moment replacement rule for 1D mirror symmetry. -/
theorem mirror1D_moment_avg {L d r : ℕ} [NeZero L] {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hM :
    (momentMatrixOn (sparseBasis1D L d r) ℓ).PosSemidef) (h1 : ℓ 1 = 1) :
    let ℓ' := siteGroupAvg (fun b : Bool ↦ if b then mirror1DPerm L else 1) ℓ
    (momentMatrixOn (sparseBasis1D L d r) ℓ').PosSemidef ∧ ℓ' 1 = 1 ∧ ℓ' (heisenberg1D L) = ℓ
    (heisenberg1D L) ∧ (∀ J₂ : ℝ, ℓ' (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂)) ∧ (∀
    x : PauliAlgebra L, ℓ' (mirror1D L x) = ℓ' x) := momAvg (fun b : Bool ↦ if b then mirror1DPerm
    L else 1) hM h1 (fun b _ hp ↦ by cases b; exacts [hp, comp_mirror1D_mem_sparseBasis1D hp])
    (fun b ↦ by cases b <;> simp [sitePermAut_one, ← mirror1D_def, mirror1D_heisenberg1D]) (fun J₂
    b ↦ by cases b <;> simp [sitePermAut_one, ← mirror1D_def, mirror1D_heisenbergJ1J2_1D]) fun x ↦
    avgEq _ (mirror1DPerm L) ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ (fun b ↦
    by cases b <;> ext <;> simp [mirror1DPerm_apply]) ℓ x
/-- Moment replacement rule for 2D dihedral symmetry. -/
theorem dihedral2D_moment_avg {L d : ℕ} [NeZero L] {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hM : (momentMatrixOn (sparseBasis2D L d) ℓ).PosSemidef) (h1 : ℓ 1 = 1) :
    let ℓ' := siteGroupAvg (dihedralSitePerm L) ℓ
    (momentMatrixOn (sparseBasis2D L d) ℓ').PosSemidef ∧ ℓ' 1 = 1 ∧ ℓ' (heisenberg2D L) = ℓ
    (heisenberg2D L) ∧ (∀ J₂ : ℝ, ℓ' (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂)) ∧ (∀
    (g : DihedralGroup 4) (x : PauliAlgebra (L * L)), ℓ' (dihedral2D L g x) = ℓ' x) :=
  momAvg (dihedralSitePerm L) hM h1 (fun g _ ↦ comp_dihedral2D_mem_sparseBasis2D g)
      (dihedral2D_heisenberg2D L) (dihedral2D_heisenbergJ1J2_2D L) fun g x ↦
      siteGroupAvg_comp_eq_of_group (dihedralSitePerm L) ℓ g x
end AxisPermutationAndMomentSymmetry

/-! ### 3. `U(1)` Spin-Rotation Invariance Along the `z`-Axis -/
section U1RotationSymmetry
private noncomputable def zG {N : ℕ} (θ : ℝ) (i : Fin N) : PauliAxis → PauliAlgebra N
  | .x => (Real.cos θ : ℂ) • sigma i .x - (Real.sin θ : ℂ) • sigma i .y
  | .y => (Real.sin θ : ℂ) • sigma i .x + (Real.cos θ : ℂ) • sigma i .y | .z => sigma i .z
private lemma csSq (θ : ℝ) : (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ =
  1 := by
  rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← sq, ← sq, Real.cos_sq_add_sin_sq, ofReal_one]
private lemma zSq {N : ℕ} (θ : ℝ) (i : Fin N) : (zG θ i .x * zG θ i .x = 1 ∧ zG θ i .y * zG θ i .y
  = 1) ∧ (zG θ i .x * zG θ i .y = I • zG θ i .z ∧ zG θ i .y * zG θ i .x = -(I • zG θ i .z)) := by
  simp only [zG, sub_eq_add_neg, ← neg_smul]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [add_mul, mul_add, smul_mul_smul_comm, sigma_sq, sigma_x_mul_y, sigma_y_mul_x] <;>
    (conv_rhs => (first | rw [← one_smul ℂ (1 : PauliAlgebra N)]
                        | rw [← one_smul ℂ (I • sigma i .z)]
                        | rw [← one_smul ℂ (-I • sigma i .z)]); rw [← csSq θ]) <;> module
private noncomputable def zH {N : ℕ} (θ : ℝ) : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N :=
  pauliAlgebraLift (zG θ) (fun i a ↦
      by cases a <;> simp [zG, IsSelfAdjoint, -ofReal_cos, -ofReal_sin]) (fun i a ↦
      by cases a; exacts [(zSq θ i).1.1, (zSq θ i).1.2, by simp [zG, sigma_sq]]) (fun i ↦ (zSq θ
      i).2.1) (fun i ↦
      by simp only [zG, add_mul, smul_mul_assoc, sigma_x_mul_z, sigma_y_mul_z]; module) (fun i ↦
      by simp only [zG, mul_sub, mul_smul_comm, sigma_z_mul_x, sigma_z_mul_y]; module) (fun i a b
    hab ↦ by
      cases a <;> cases b <;> simp_all [zG, add_mul, mul_add, sub_mul, mul_sub, sigma_x_mul_y,
          sigma_y_mul_x, sigma_x_mul_z, sigma_z_mul_x, sigma_y_mul_z, sigma_z_mul_y] <;> module)
    (fun i j hij b c' ↦ by
      cases b <;> cases c' <;> simp only [zG, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, sigma_mul_comm_of_ne hij] <;> module)
private lemma zHS {N : ℕ} (θ : ℝ) (i : Fin N) (a : PauliAxis) : zH θ (sigma i a) = zG θ i a :=
  pauliAlgebraLift_sigma (zG θ) _ _ _ _ _ _ _ i a
private lemma zHC {N : ℕ} (θ₁ θ₂ : ℝ) : (zH (N := N) θ₁).comp (zH θ₂) = zH (θ₁ + θ₂) := by
  ext i a; cases a <;> simp only [StarAlgHom.comp_apply, zHS, zG, map_sub, map_add, map_smul,
      Real.cos_add, Real.sin_add, ofReal_sub, ofReal_add, ofReal_mul] <;> module
private lemma zHZ {N} : zH (N := N) 0 = StarAlgHom.id ℂ _ := by
  ext i a; cases a <;> simp [zHS, zG]
/-- `U(1)` spin-rotation `*`-automorphism `R_z(θ)` around the `z`-axis. -/
noncomputable def zRotAut {N : ℕ} (θ : ℝ) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N :=
  mkAut (zH θ) (zH (-θ)) (fun _ _ ↦ DFunLike.congr_fun ((zHC (N := N) (-θ) θ).trans ((congrArg zH
      (neg_add_cancel θ)).trans zHZ)) _) (fun _ _ ↦ DFunLike.congr_fun ((zHC (N := N) θ
      (-θ)).trans ((congrArg zH (add_neg_cancel θ)).trans zHZ)) _)
@[simp, grind =] theorem zRotAut_sigma_x {N : ℕ} (θ : ℝ) (i : Fin N) : zRotAut θ (sigma i .x) =
  (Real.cos θ : ℂ) • sigma i .x - (Real.sin θ : ℂ) • sigma i .y := zHS θ i .x
@[simp, grind =] theorem zRotAut_sigma_y {N : ℕ} (θ : ℝ) (i : Fin N) : zRotAut θ (sigma i .y) =
  (Real.sin θ : ℂ) • sigma i .x + (Real.cos θ : ℂ) • sigma i .y := zHS θ i .y
@[simp, grind =] theorem zRotAut_sigma_z {N : ℕ} (θ : ℝ) (i : Fin N) : zRotAut θ (sigma i .z) =
  sigma i .z := zHS θ i .z
theorem zRotAut_zero (N : ℕ) : zRotAut (N := N) 0 = 1 := eqExt fun _ a ↦ by cases a <;> simp
theorem zRotAut_add {N : ℕ} (θ₁ θ₂ : ℝ) : zRotAut (N := N) (θ₁ + θ₂) = zRotAut θ₁ * zRotAut θ₂ :=
  eqExt fun i a ↦ (DFunLike.congr_fun (zHC (N := N) θ₁ θ₂) (sigma i a)).symm
theorem zRotAut_comp {N : ℕ} (θ₁ θ₂ : ℝ) (x : PauliAlgebra N) : zRotAut θ₁ (zRotAut θ₂ x) =
  zRotAut (θ₁ + θ₂) x := by rw [← StarAlgEquiv.mul_apply, ← zRotAut_add]
theorem zRotAut_symm {N : ℕ} (θ : ℝ) : (zRotAut (N := N) θ).symm = zRotAut (-θ) :=
  eqExt fun _ _ ↦ by
    rw [(zRotAut θ).symm_apply_eq, zRotAut_comp, add_neg_cancel, zRotAut_zero]; rfl
theorem zRotAut_pair_sum {N : ℕ} (θ : ℝ) (i j : Fin N) : zRotAut θ (∑ a : PauliAxis, sigma i a *
  sigma j a) = ∑ a : PauliAxis, sigma i a * sigma j a := by
  simp only [sum_pauliAxis, map_add, map_mul, zRotAut_sigma_x, zRotAut_sigma_y, zRotAut_sigma_z]
  rw [← one_smul ℂ (sigma i .x * sigma j .x + sigma i .y * sigma j .y), ← csSq θ]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_smul_comm]; module
theorem zRotAut_heisenberg1D (θ : ℝ) (L : ℕ) [NeZero L] : zRotAut θ (heisenberg1D L) =
  heisenberg1D L := map_heisenberg1D_of_sum _ (zRotAut_pair_sum θ)
theorem zRotAut_heisenbergJ1J2_1D (θ : ℝ) (L : ℕ) [NeZero L] (J₂ : ℝ) : zRotAut θ
  (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (zRotAut_pair_sum θ)
theorem zRotAut_heisenberg2D (θ : ℝ) (L : ℕ) [NeZero L] : zRotAut θ (heisenberg2D L) =
  heisenberg2D L := map_heisenberg2D_of_sum _ (zRotAut_pair_sum θ)
theorem zRotAut_heisenbergJ1J2_2D (θ : ℝ) (L : ℕ) [NeZero L] (J₂ : ℝ) : zRotAut θ
  (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (zRotAut_pair_sum θ)
theorem zRotAut_totalMag (θ : ℝ) (N : ℕ) : zRotAut θ (∑ i : Fin N, sigma i .z) = ∑ i : Fin N,
  sigma i .z := by simp [map_sum]
end U1RotationSymmetry

/-! ### 4. Table 2 (`blocksize`) Exact Formulas and `N = 100, d = 4` Evaluations -/
section Table2BlockSizes
open StarAlgebra.SelfAdjointFreeAlgebra
theorem card_pauliGen (N : ℕ) : Fintype.card (PauliGen N) = 3 * N := by
  rw [Fintype.card_prod, Fintype.card_fin, card_pauliAxis, mul_comm]
/-- Table 2, Row 1: `|W_d| = ((3N)^{d+1} - 1) / (3N - 1)` for `N ≥ 1`. -/
theorem card_boundedWord_pauliGen {N : ℕ} (hN : 1 ≤ N) (d : ℕ) : Fintype.card (BoundedWord
  (PauliGen N) d) = ((3 * N) ^ (d + 1) - 1) / (3 * N - 1) := by
  rw [card_boundedWord, card_pauliGen]; refine Nat.eq_div_of_mul_eq_left (by omega) ?_
  zify [show 1 ≤ 3 * N by omega, Nat.one_le_pow (d + 1) (3 * N) (by omega)]
  simpa [Nat.cast_sum] using geom_sum_mul ((3 * N : ℤ)) (d + 1)
/-- Table 2, Row 2: `|W̃_d| = ∑_{i=0}^{\min(d, N)} \binom{N}{i} 3^i`. -/
theorem card_boundedPauliString_table2 (N d : ℕ) : Fintype.card (BoundedPauliString N d) = ∑ i ∈
  Finset.range (min d N + 1), Nat.choose N i * 3 ^ i := card_boundedPauliString_min N d
private lemma cInj {L j : ℕ} [NeZero L] (hj1 : 1 ≤ j) (hjL : j < L) {i₁ i₂ : Fin L}
  {a₁ a₂ : Fin j → PauliAxis} (h : contigPauliString i₁ j a₁ = contigPauliString i₂ j a₂) : i₁ =
  i₂ ∧ a₁ = a₂ := by
  have hi : i₁ = i₂ := by_contra fun hne ↦ by
    have heq s : (s - i₁).val < j ↔ (s - i₂).val < j := by
      have hs := congrArg Option.isSome (congrFun h s); simp only [contigPauliString_def] at hs
      split_ifs at hs <;> simp_all; omega
    have h0 := (heq i₁).mp (by simp; omega)
    have h1v : (1 : Fin L).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
    have hle : (1 : Fin L).val ≤ (i₁ - i₂).val := h1v ▸ Nat.pos_of_ne_zero fun z ↦ hne
        (sub_eq_zero.mp (Fin.ext z))
    have h1 := (heq (i₁ - 1)).mpr (by rw [sub_right_comm, Fin.coe_sub_iff_le.mpr hle, h1v]; omega)
    rw [sub_right_comm, sub_self, zero_sub, Fin.val_neg', h1v, Nat.mod_eq_of_lt
        (by omega : L - 1 < L)] at h1; omega
  subst hi; exact ⟨rfl, funext fun k ↦ Option.some.inj
      (by simpa [contigPauliString_apply_shift i₁ hjL.le] using congrFun h (shiftFin i₁ k.1))⟩
private def u1D (L d : ℕ) (T : ∀ j, Finset (Fin j → PauliAxis)) : Finset (PauliString
  L) := (Icc 1 d).biUnion fun j ↦ univ.biUnion fun i : Fin L ↦ (T j).image (contigPauliString i j)
private lemma sb1 (L d : ℕ) [NeZero L] : sparseBasis1D L d 1 = insert (fun _ : Fin L ↦ none) (u1D
  L d fun _ ↦ univ) := by
  ext p; simp only [u1D, sparseBasis1D_def, mem_union, Icc_eq_empty (by decide : ¬2 ≤ 1),
      biUnion_empty, ite_self, notMem_empty, or_false, mem_insert, mem_biUnion, mem_range,
      mem_Icc, mem_univ, mem_image, true_and]; refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, i, a, rfl⟩; rcases Nat.eq_zero_or_pos j with rfl | hj0
    exacts [Or.inl (contigPauliString_zero i a), Or.inr ⟨j, ⟨hj0, by omega⟩, i, a, rfl⟩]
  · rintro (rfl | ⟨j, ⟨_, hj⟩, i, a, rfl⟩); exacts [⟨0, Nat.zero_lt_succ d, 0, Fin.elim0,
        contigPauliString_zero 0 Fin.elim0⟩, ⟨j, by omega, i, a, rfl⟩]
private lemma cardU {L d : ℕ} [NeZero L] (hd : d < L) (T : ∀ j, Finset (Fin j → PauliAxis)) :
  (insert (fun _ : Fin L ↦ none) (u1D L d T)).card = 1 + L * ∑ j ∈ Icc 1 d, (T j).card := by
  have dC i {j} (hj : j ≤ L) (a : Fin j → PauliAxis) : pauliStringDeg (contigPauliString i j a) =
      j := (pauliStringDeg_def _).trans <| (card_bij (fun s _ ↦ (s - i).val) (fun s hs ↦
    mem_range.mpr <| by
      simp only [mem_pauliStringSupport, contigPauliString_def] at hs; split_ifs at hs <;>
    simp_all) (fun _ _ _ _ h ↦ sub_left_inj.mp (Fin.ext h)) fun k hk ↦ ⟨shiftFin i k, by
      simp [mem_pauliStringSupport, contigPauliString_apply_shift i hj a ⟨k, mem_range.mp hk⟩],
    zsmul_one_fin_sub_val i (lt_of_lt_of_le (mem_range.mp hk) hj)⟩).trans (card_range j)
  rw [card_insert_of_notMem (by
      simp only [u1D, mem_biUnion, mem_Icc, mem_univ, mem_image, true_and]
      rintro ⟨j, hj, i, a, _, h⟩
      simpa [contigPauliString_def, show 0 < j by omega] using congrFun h i),
    add_comm 1, u1D, card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [mem_coe, mem_Icc, mem_biUnion, mem_univ, mem_image, true_and] at hj₁ hj₂ hp₁ hp₂
      rcases hp₁ with ⟨i₁, a₁, _, rfl⟩; rcases hp₂ with ⟨i₂, a₂, _, h₂⟩
      exact hne ((dC i₁ (by omega) a₁).symm.trans (h₂ ▸ dC i₂ (by omega) a₂))]
  rw [sum_congr rfl fun j hj ↦ ?_, ← mul_sum]; obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  rw [card_biUnion fun i₁ _ i₂ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases mem_image.mp h₂ with ⟨_, _, h₂⟩
      exact hne (cInj hj1 (hj2.trans_lt hd) h₂.symm).1]
  simp [card_image_of_injective _ fun _ _ h ↦ (cInj hj1 (hj2.trans_lt hd) h).2]
/-- Table 2, Row 3: for `d < L`, `|B_d| = 3L(3^d - 1)/2 + 1` (at `r = 1`). -/
theorem card_sparseBasis1D_one {L d : ℕ} [NeZero L] (hd : d < L) : (sparseBasis1D L d 1).card = 3
  * L * (3 ^ d - 1) / 2 + 1 := by
  have htwo : 2 * (∑ j ∈ Icc 1 d, 3 ^ j) = 3 * (3 ^ d - 1) := Nat.rec (by simp) (fun m ih ↦ by
      have := Nat.one_le_pow m 3 (by norm_num)
      rw [sum_Icc_succ_top (by omega), mul_add, ih, pow_succ]; omega) d
  rw [sb1 L d, cardU hd, add_comm 1]; congr 1
  simp only [card_univ, Fintype.card_fun, card_pauliAxis, Fintype.card_fin]
  exact Nat.eq_div_of_mul_eq_right (by norm_num) (by rw [mul_left_comm, htwo]; ring)
private def sfSet (j : ℕ) : Finset (Fin j → PauliAxis) :=
  univ.filter fun a ↦ (∏ k, sXY (a k)) = 1 ∧ (∏ k, sYZ (a k)) = 1
private lemma sf4 (j : ℕ) : (4 : ℤ) * ((sfSet j).card : ℤ) = (3 : ℤ) ^ j + 3 * (-1 : ℤ) ^ j := by
  have hp (s : PauliAxis → ℤˣ) (hs : (s .x : ℤ) + s .y + s .z = -1) : ∑ a : Fin j → PauliAxis, ∏
      k, (s (a k) : ℤ) = (-1 : ℤ) ^ j := by
    simpa [sum_pauliAxis, hs] using (Fintype.prod_sum fun (_ : Fin j) a ↦ (s a : ℤ)).symm
  have h4 (u v : ℤˣ) : (4 : ℤ) * (if u = 1 ∧ v = 1 then (1 : ℕ) else 0) = 1 + u + v + u * v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
      <;> decide
  simp only [sfSet, card_filter, Nat.cast_sum, mul_sum, h4, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fun, card_pauliAxis, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; simp_rw [← prod_mul_distrib, ← Units.val_mul]; rw [hp sXY (by simp [sXY_def]), hp sYZ
    (by simp [sYZ_def]), hp (fun a ↦ sXY a * sYZ a) (by simp [sXY_def, sYZ_def])]; ring
/-- Table 2, Row 4 (`1 ≤ d < L`): `1 + |B_d^{(1)}|/L = (3^{d+1}-1)/8` (odd) or `(3^{d+1}+5)/8`. -/
theorem subbasis_zero_block_count_1D {L d : ℕ} [NeZero L] (h1 : 1 ≤ d) (hd : d < L) : 1 +
  (signSubbasis (sparseBasis1D L d 1) 0).card / L = if Odd d then (3 ^ (d + 1) - 1) / 8 else (3 ^
  (d + 1) + 5) / 8 := by
  have hsub : signSubbasis (sparseBasis1D L d 1) 0 = insert (fun _ : Fin L ↦ none) (u1D L d
      sfSet) := by
    ext p; simp only [mem_signSubbasis, sb1 L d, u1D, sfSet, mem_insert, mem_biUnion, mem_Icc,
        mem_univ, mem_image, mem_filter, true_and, modelSignClass_def]; refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨j, hj, i, a, _, rfl⟩, hc⟩; · exact Or.inl rfl
      simp only [stringSign_contigPauliString (hj.2.trans hd.le)] at hc
      split_ifs at hc with h1 h2
      exacts [Or.inr ⟨j, hj, i, a, ⟨h1, h2⟩, rfl⟩, absurd hc (by decide),
        absurd hc (by decide), absurd hc (by decide)]
    · rintro (rfl | ⟨j, hj, i, a, ha, rfl⟩)
      exacts [⟨Or.inl rfl, by simp [stringSign_def]⟩, ⟨Or.inr ⟨j, hj, i, a, rfl⟩,
          by simp [stringSign_contigPauliString (hj.2.trans hd.le), ha.1, ha.2]⟩]
  have hZ : (8 : ℤ) * (1 + ∑ j ∈ Icc 1 d, ((sfSet j).card : ℤ)) = (3 : ℤ) ^ (d + 1) + 2 + 3 *
    (-1 : ℤ) ^ d := Nat.rec (by simp) (fun m ih ↦ by
      have hsf := sf4 (m + 1); rw [pow_succ (-1 : ℤ) m] at hsf ⊢
      rw [sum_Icc_succ_top (by omega), ← add_assoc, mul_add, ih, pow_succ _ (m + 1)]; linarith) d
  rw [hsub, cardU hd sfSet, add_comm 1 (L * _), Nat.mul_add_div (NeZero.pos L), Nat.div_eq_of_lt
      (by omega : 1 < L), add_zero]
  split_ifs with hodd <;>
    [rw [hodd.neg_one_pow] at hZ; rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow] at hZ] <;>
    exact Nat.eq_div_of_mul_eq_right (by norm_num)
      (by zify [Nat.one_le_pow (d + 1) 3 (by norm_num)]; linarith)
/-- Table 2 concrete evaluations at `N = 100, d = 4`. -/
theorem table2_eval_N100_d4 : Fintype.card (StarAlgebra.SelfAdjointFreeAlgebra.BoundedWord
  (PauliGen 100) 4) = 8127090301 ∧ Fintype.card (BoundedPauliString 100 4) = 322029976 ∧
  (sparseBasis1D 100 4 1).card = 12001 ∧ 1 + (signSubbasis (sparseBasis1D 100 4 1) 0).card / 100 =
  31 := ⟨by rw [card_boundedWord_pauliGen (by norm_num)]; norm_num, by
      simp only [card_boundedPauliString_table2, show min 4 100 + 1 = 5 by decide,
          sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]; decide,
    by rw [card_sparseBasis1D_one (by norm_num)]; norm_num,
      by rw [subbasis_zero_block_count_1D (by norm_num) (by norm_num)]; simp [Nat.odd_iff]⟩
end Table2BlockSizes

end Papers.arxiv_2604_01555
