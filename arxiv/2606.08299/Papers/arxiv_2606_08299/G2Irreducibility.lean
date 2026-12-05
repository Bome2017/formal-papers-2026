module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.G2Decomposition

/-!
# $G_2$-Irreducibility of $W$ and Schur Commutant Algebra

Formalizes Section 4.1 (Schur-theoretic reduction) of Grigorian (arXiv:2606.08299): proves
$G_2$-irreducibility of $\mathbf{1}, \mathbf{7}_{\mathrm{re}}, \mathbf{7}_{\mathrm{im}},
\mathbf{14}, \mathbf{27}$ in $W = \mathbb{O} \otimes_{\mathbb{R}} V$, Schur's lemma on each
isotypic block, and $\mathrm{End}_{G_2}(W) \cong \mathbb{R} \oplus M_2(\mathbb{R}) \oplus
\mathbb{R} \oplus \mathbb{R}$.
-/

public section
namespace Papers.arxiv_2606_08299

section SignTables
private def tA : Fin 7 → ℤ × Fin 7 := ![(1, 0), (1, 2), (-1, 1), (1, 3), (1, 4), (-1, 6), (1, 5)]
private def tB : Fin 7 → ℤ × Fin 7 := ![(1, 0), (1, 1), (1, 2), (1, 4), (-1, 3), (-1, 6), (1, 5)]
private def tC : Fin 7 → ℤ × Fin 7 := ![(1, 0), (1, 3), (1, 4), (1, 5), (1, 6), (1, 1), (1, 2)]
private def tGam : Fin 7 → ℤ × Fin 7 :=
  ![(-1, 0), (-1, 1), (1, 2), (1, 3), (-1, 4), (-1, 5), (1, 6)]
private abbrev S14 : Finset (Fin 7 × Fin 7) := {(3, 6), (6, 3), (4, 5), (5, 4)}
private def compT (f g : Fin 7 → ℤ × Fin 7) (k : Fin 7) : ℤ × Fin 7 :=
  ((f (g k).2).1 * (g k).1, (f (g k).2).2)
private def powT (t : Fin 7 → ℤ × Fin 7) : ℕ → Fin 7 → ℤ × Fin 7
  | 0 => fun k ↦ (1, k) | n + 1 => compT (powT t n) t
private lemma same_block_27 {i j : Fin 7} (hij : i ≠ j)
    (h1 : (powT tA 2 i).1 * (powT tA 2 j).1 ≠ -1)
    (h2 : (powT tB 2 i).1 * (powT tB 2 j).1 ≠ -1) : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) := by
  revert hij h1 h2; fin_cases i <;> fin_cases j <;> decide
private lemma surv_pair_14 {i j : Fin 7} (hij : i ≠ j)
    (h1 : (powT tB 2 i).1 * (powT tB 2 j).1 ≠ -1) (h2 : (tGam i).1 * (tGam j).1 ≠ -1) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i, j) ∈ S14 := by
  revert hij h1 h2; fin_cases i <;> fin_cases j <;> decide
end SignTables

noncomputable section
open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section G2Irreducibility
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Equivariance, irreducibility, and the $\mathbf{1}$ and $\mathbf{7}$ summands -/

/-- An `ℝ`-linear endomorphism of $W$ is $G_2$-equivariant if it commutes with `diagAction iso g`
for every $g \in G_2$. -/
def IsG2Equivariant (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : octW V →ₗ[ℝ] octW V) : Prop :=
  ∀ g : AlgAut, T ∘ₗ (diagAction iso g).toLinearMap = (diagAction iso g).toLinearMap ∘ₗ T

theorem isG2Equivariant_iff_forall_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (T : octW V →ₗ[ℝ] octW V) : IsG2Equivariant iso T ↔
      ∀ g : AlgAut, ∀ w : octW V, T (diagAction iso g w) = diagAction iso g (T w) :=
  ⟨fun h g w ↦ DFunLike.congr_fun (h g) w, fun h g ↦ LinearMap.ext (h g)⟩

/-- A submodule $S \subseteq W$ is $G_2$-irreducible if it is nonzero, $G_2$-invariant, and
admits no proper nonzero $G_2$-invariant submodules. -/
def IsG2Irreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (S : Submodule ℝ (octW V)) : Prop :=
  S ≠ ⊥ ∧ (∀ g : AlgAut, diagAction iso g '' (S : Set (octW V)) = S) ∧
    ∀ T : Submodule ℝ (octW V), T ≤ S →
      (∀ g : AlgAut, ∀ w ∈ T, diagAction iso g w ∈ T) → T = ⊥ ∨ T = S

section PrivateCore
variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
private lemma irr_of_mem (S : Submodule ℝ (octW V)) (hne : S ≠ ⊥)
    (hinv : ∀ g : AlgAut, ∀ w ∈ S, diagAction iso g w ∈ S)
    (hirr : ∀ T ≤ S, (∀ g : AlgAut, ∀ w ∈ T, diagAction iso g w ∈ T) → T = ⊥ ∨ T = S) :
    IsG2Irreducible iso S :=
  ⟨hne, fun g ↦ Set.Subset.antisymm (fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸ hinv g w hw) fun w hw ↦
    ⟨diagAction iso g⁻¹ w, hinv g⁻¹ w hw,
      by rw [← diagAction_symm, LinearIsometryEquiv.apply_symm_apply]⟩, hirr⟩
private lemma irr_of_range {M : Type*} [AddCommGroup M] [Module ℝ M] (ι : M →ₗ[ℝ] octW V)
    (hinj : Function.Injective ι) (ρ : AlgAut → M →ₗ[ℝ] M) {x₀ : M} (hx₀ : x₀ ≠ 0)
    (heq : ∀ g x, ι (ρ g x) = diagAction iso g (ι x))
    (hirr : ∀ U : Submodule ℝ M, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsG2Irreducible iso (LinearMap.range ι) := by
  refine irr_of_mem iso _ (fun hb ↦ hx₀ (hinj (by
      simpa using (hb ▸ ⟨x₀, rfl⟩ : ι x₀ ∈ (⊥ : Submodule ℝ _)))))
    (by rintro g _ ⟨x, rfl⟩; exact ⟨ρ g x, heq g x⟩) fun T hT hTinv ↦ ?_
  rcases hirr (T.comap ι) (fun g x hx ↦ by change ι (ρ g x) ∈ T; rw [heq]; exact hTinv g _ hx)
    with h | h
  · exact Or.inl (by rw [← Submodule.map_comap_eq_of_le hT, h, Submodule.map_bot])
  · exact Or.inr (by rw [← Submodule.map_comap_eq_of_le hT, h, Submodule.map_top])
private lemma inner_fano {i j : Fin 7} (h : i ≠ j) : ⟪fanoBasis i, fanoBasis j⟫_ℝ = 0 := by
  rw [orthonormal_iff_ite.1 fanoBasis.orthonormal, ite_eq_right_iff.mpr fun he ↦ absurd he h]
private lemma norm_fanoV (k : Fin 7) : ‖iso.symm (fanoBasis k)‖ = 1 := by
  rw [iso.symm.norm_map, fanoBasis.orthonormal.1 k]
private lemma inner_fanoV {i j : Fin 7} (h : i ≠ j) :
    ⟪iso.symm (fanoBasis i), iso.symm (fanoBasis j)⟫_ℝ = 0 := by
  rw [iso.symm.inner_map_map, inner_fano h]
private lemma unit_smul_norm {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
private lemma exists_g2V_eq {u v : V} (h : ‖u‖ = ‖v‖) : ∃ g : AlgAut, g2ActionV iso g u = v :=
  let ⟨g, hg⟩ := @AlgAut.exists_map_eq_of_norm_eq (iso u) (iso v) (by simpa using h)
  ⟨g, by rw [g2ActionV_apply, hg, iso.symm_apply_apply]⟩
private lemma exists_g2V_pair {a b a' b' : V} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (hab : ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ) : ∃ g : AlgAut, g2ActionV iso g a = a' ∧ g2ActionV iso g b = b' :=
  let ⟨g, ha', hb'⟩ := @AlgAut.exists_map_pair_eq (iso a) (iso b) (iso a') (iso b')
    (by simpa using ha) (by simpa using hb) (by simpa using hab)
  ⟨g, by rw [g2ActionV_apply, ha', iso.symm_apply_apply],
    by rw [g2ActionV_apply, hb', iso.symm_apply_apply]⟩
private lemma g2ActionV_irr (U : Submodule ℝ V) (hinv : ∀ g, ∀ v ∈ U, g2ActionV iso g v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hU : U = ⊥; · exact Or.inl hU
  right; rw [eq_top_iff]; obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  intro x _; by_cases hx : x = 0; · subst hx; exact U.zero_mem
  obtain ⟨g, hg⟩ := exists_g2V_eq iso ((unit_smul_norm hv0).trans (unit_smul_norm hx).symm)
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm ▸
    U.smul_mem ‖x‖ (hg ▸ hinv g (‖v‖⁻¹ • v) (U.smul_mem _ hv))
private lemma g2ActionV_schur {A : V →ₗ[ℝ] V}
    (hA : ∀ g : AlgAut, ∀ v : V, g2ActionV iso g (A v) = A (g2ActionV iso g v)) :
    ∃ c : ℝ, A = c • LinearMap.id := by
  let u₀ := iso.symm (fanoBasis 0); let c : ℝ := ⟪A u₀, u₀⟫_ℝ
  have hunit (u : V) (hu : ‖u‖ = 1) : A u = c • u := by
    let w := A u - ⟪A u, u⟫_ℝ • u
    have hur : ⟪u, w⟫_ℝ = 0 := by
      simp [w, inner_sub_right, real_inner_smul_right, hu, real_inner_comm (A u) u]
    obtain ⟨γ, hγu, hγw⟩ := @exists_algAut_fix_neg_of_inner_zero (iso u) (iso w)
      (by simpa [iso.norm_map] using hu) (by simpa [iso.inner_map_map] using hur)
    have hneg := ((g2ActionV iso γ).inner_map_map (A u) w).symm
    rw [hA, g2ActionV_apply, hγu, iso.symm_apply_apply, g2ActionV_apply, hγw, map_neg,
      iso.symm_apply_apply, inner_neg_right] at hneg
    have hAu : A u = ⟪A u, u⟫_ℝ • u := sub_eq_zero.mp (inner_self_eq_zero.mp (by
      change ⟪A u - ⟪A u, u⟫_ℝ • u, w⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, hur, mul_zero, sub_zero]; linarith))
    obtain ⟨g, hg⟩ := exists_g2V_eq iso ((norm_fanoV iso 0).trans hu.symm); rw [hAu]; congr 1
    dsimp only [c]; rw [← (g2ActionV iso g).inner_map_map (A u₀) u₀, hA, hg]
  refine ⟨c, LinearMap.ext fun x ↦ ?_⟩; by_cases hx : x = 0; · subst hx; simp
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x, map_smul, hunit _ (unit_smul_norm hx),
    smul_comm]; simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
end PrivateCore

/-- The $1$-dimensional summand $\mathbf{1} \subset W$ is $G_2$-irreducible. -/
theorem g2Rep1_isIrreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : IsG2Irreducible iso (g2Rep1 iso) := by
  refine irr_of_mem iso _ (fun hb ↦ by
      have h1 := finrank_g2Rep1 iso; rw [hb, finrank_bot] at h1; exact one_ne_zero h1.symm)
    (fun g _ hw ↦ diagAction_mem_g2Rep1 iso g hw) fun T hT _ ↦ ?_
  by_cases hTbot : T = ⊥; · exact Or.inl hTbot
  obtain ⟨w, hwT, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTbot
  obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp (hT hwT)
  right; refine le_antisymm hT ?_; rw [g2Rep1_eq_span iso, Submodule.span_singleton_le_iff_mem]
  exact (inv_smul_smul₀ (fun h : c = 0 ↦ hw0 (by rw [h, zero_smul]))
    (tensorOfEnd iso LinearMap.id)) ▸ T.smul_mem c⁻¹ hwT

/-- The real $7$-dimensional summand $\mathbf{7}_{\mathrm{re}} \subset W$ is $G_2$-irreducible. -/
theorem g2Rep7Real_isIrreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    IsG2Irreducible iso (g2Rep7Real V) := by
  rw [show g2Rep7Real V = LinearMap.range (tensorOfRealLM V) by
    ext w; simp [mem_g2Rep7Real_iff, eq_comm]]
  exact irr_of_range iso (tensorOfRealLM V) (fun _ _ h ↦ tensorOfReal_injective (by simpa using h))
    (fun g ↦ (g2ActionV iso g).toLinearMap) (x₀ := iso.symm (fanoBasis 0))
    (norm_ne_zero_iff.mp (by rw [norm_fanoV]; norm_num))
    (fun g v ↦ by simp [g2ActionV_apply]) (g2ActionV_irr iso)

/-- The imaginary $7$-dimensional summand $\mathbf{7}_{\mathrm{im}} \subset W$ is
$G_2$-irreducible. -/
theorem g2Rep7Imag_isIrreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    IsG2Irreducible iso (g2Rep7Imag iso) := by
  rw [show g2Rep7Imag iso = LinearMap.range (tensorOfEndLM iso ∘ₗ crossEndLM iso) by
    ext w; simp [mem_g2Rep7Imag_iff iso, eq_comm]]
  exact irr_of_range iso (tensorOfEndLM iso ∘ₗ crossEndLM iso)
    (fun _ _ h ↦ crossEndLM_injective iso (tensorOfEnd_injective iso (by simpa using h)))
    (fun g ↦ (g2ActionV iso g).toLinearMap) (x₀ := iso.symm (fanoBasis 0))
    (norm_ne_zero_iff.mp (by rw [norm_fanoV]; norm_num))
    (fun g u ↦ by simp only [LinearMap.comp_apply, tensorOfEndLM_apply, crossEndLM_apply,
      diagAction_tensorOfEnd_eq_conjG2, conjG2_crossEnd]; rfl) (g2ActionV_irr iso)

/-! ### Fano Cayley-triple automorphisms, finite averaging, and general Schur reduction -/

section PrivateFano
private lemma cross_signed_fano {a b c : ℤ} {i j k : Fin 7}
    (h : ∀ m : Fin 7, a * b * g2TripleSign i j m = if m = k then c else 0) :
    imaginaryCross ((a : ℝ) • fanoBasis i) ((b : ℝ) • fanoBasis j) = (c : ℝ) • fanoBasis k := by
  rw [imaginaryCross_smul_left, imaginaryCross_smul_right, imaginaryCross_fanoBasis,
    Finset.smul_sum, Finset.smul_sum]
  simp_rw [smul_smul, ← mul_assoc, ← Int.cast_mul, h, apply_ite (Int.cast (R := ℝ)),
    Int.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]; simp
private lemma inner_signed_fano (a b : ℤ) {i j : Fin 7} (hij : i ≠ j) :
    ⟪(a : ℝ) • fanoBasis i, (b : ℝ) • fanoBasis j⟫_ℝ = 0 := by
  rw [Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul, real_inner_smul_left,
    real_inner_smul_right, ← Submodule.coe_inner, inner_fano hij, mul_zero, mul_zero]
private lemma fc_pos {i j k : Fin 7} (h : ∀ m, g2TripleSign i j m = if m = k then 1 else 0) :
    imaginaryCross (fanoBasis i) (fanoBasis j) = fanoBasis k := by
  simpa using cross_signed_fano (a := 1) (b := 1) (c := 1) (i := i) (j := j) (k := k) (by simpa)
private lemma fc23 : imaginaryCross (fanoBasis 2) (fanoBasis 3) = -fanoBasis 6 := by
  have h := cross_signed_fano (a := 1) (b := 1) (c := -1) (i := 2) (j := 3) (k := 6) (by decide)
  simp only [Int.cast_one, one_smul] at h; rw [h]; exact Subtype.ext (by ext <;> simp)
private lemma algAut_eq_fano {g h : AlgAut}
    (h0 : g.restrictImag (fanoBasis 0) = h.restrictImag (fanoBasis 0))
    (h1 : g.restrictImag (fanoBasis 1) = h.restrictImag (fanoBasis 1))
    (h3 : g.restrictImag (fanoBasis 3) = h.restrictImag (fanoBasis 3)) : g = h := by
  have step (k : Fin 7) {i j : Fin 7} (hfc : ∀ m, g2TripleSign i j m = if m = k then 1 else 0)
      (hi : g.restrictImag (fanoBasis i) = h.restrictImag (fanoBasis i))
      (hj : g.restrictImag (fanoBasis j) = h.restrictImag (fanoBasis j)) :
      g.restrictImag (fanoBasis k) = h.restrictImag (fanoBasis k) := by
    simp only [← fc_pos hfc, AlgAut.map_imaginaryCross, hi, hj]
  have h2 := step 2 (by decide) h0 h1; have h4 := step 4 (by decide) h0 h3
  have h5 := step 5 (by decide) h1 h3
  have h6 : g.restrictImag (fanoBasis 6) = h.restrictImag (fanoBasis 6) := by
    simp only [show fanoBasis 6 = -imaginaryCross (fanoBasis 2) (fanoBasis 3) by
      rw [fc23, neg_neg], map_neg, AlgAut.map_imaginaryCross, h2, h3]
  exact AlgAut.restrictImag_injective (LinearIsometryEquiv.toLinearEquiv_inj.mp <|
    LinearEquiv.toLinearMap_inj.mp <| fanoBasis.toBasis.ext fun i ↦ by
      rw [OrthonormalBasis.coe_toBasis]; fin_cases i <;> assumption)
private def Realizes (g : AlgAut) (t : Fin 7 → ℤ × Fin 7) : Prop :=
  ∀ k : Fin 7, g.restrictImag (fanoBasis k) = ((t k).1 : ℝ) • fanoBasis (t k).2
private abbrev ValidTable (t : Fin 7 → ℤ × Fin 7) : Prop :=
  (∀ k : Fin 7, (t k).1 = 1 ∨ (t k).1 = -1) ∧
  (t 0).2 ≠ (t 1).2 ∧ (t 0).2 ≠ (t 3).2 ∧ (t 1).2 ≠ (t 3).2 ∧ (t 2).2 ≠ (t 3).2 ∧
  (∀ m, (t 0).1 * (t 1).1 * g2TripleSign (t 0).2 (t 1).2 m = if m = (t 2).2 then (t 2).1 else 0) ∧
  (∀ m, (t 0).1 * (t 3).1 * g2TripleSign (t 0).2 (t 3).2 m = if m = (t 4).2 then (t 4).1 else 0) ∧
  (∀ m, (t 1).1 * (t 3).1 * g2TripleSign (t 1).2 (t 3).2 m = if m = (t 5).2 then (t 5).1 else 0) ∧
  (∀ m, (t 2).1 * (t 3).1 * g2TripleSign (t 2).2 (t 3).2 m = if m = (t 6).2 then -(t 6).1 else 0)
private lemma exists_fanoAut (t : Fin 7 → ℤ × Fin 7) (ht : ValidTable t) :
    ∃ g : AlgAut, Realizes g t := by
  rcases ht with ⟨hs, hi01, hi03, hi13, hi23, h01, h03, h13, h23⟩
  have hn (k : Fin 7) : ‖((t k).1 : ℝ) • fanoBasis (t k).2‖ = 1 := by
    have hsn : ‖((t k).1 : ℝ)‖ = 1 := by rcases hs k with h | h <;> rw [h] <;> norm_num
    rw [norm_smul, hsn, one_mul, fanoBasis.orthonormal.1]
  have h3o : fanoBasis 3 ∈ (quatSubalgebraImag (fanoBasis 0) (fanoBasis 1))ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff, fc_pos (i := 0) (j := 1) (k := 2) (by decide)]
    exact ⟨inner_fano (by decide), inner_fano (by decide), inner_fano (by decide)⟩
  have hco : ((t 3).1 : ℝ) • fanoBasis (t 3).2 ∈ (quatSubalgebraImag
      (((t 0).1 : ℝ) • fanoBasis (t 0).2) (((t 1).1 : ℝ) • fanoBasis (t 1).2))ᗮ := by
    rw [mem_orthogonal_quatSubalgebraImag_iff, cross_signed_fano h01]
    exact ⟨inner_signed_fano _ _ hi03.symm, inner_signed_fano _ _ hi13.symm,
      inner_signed_fano _ _ hi23.symm⟩
  obtain ⟨g, h0, h1, h3⟩ := AlgAut.exists_map_cayleyTriple (fanoBasis.orthonormal.1 0)
    (fanoBasis.orthonormal.1 1) (inner_fano (by decide)) (fanoBasis.orthonormal.1 3) h3o
    (hn 0) (hn 1) (inner_signed_fano _ _ hi01) (hn 3) hco
  have step {i j : Fin 7} (k : Fin 7) (hfc : ∀ m, g2TripleSign i j m = if m = k then 1 else 0)
      (ht' : ∀ m, (t i).1 * (t j).1 * g2TripleSign (t i).2 (t j).2 m =
        if m = (t k).2 then (t k).1 else 0)
      (hi : g.restrictImag (fanoBasis i) = ((t i).1 : ℝ) • fanoBasis (t i).2)
      (hj : g.restrictImag (fanoBasis j) = ((t j).1 : ℝ) • fanoBasis (t j).2) :
      g.restrictImag (fanoBasis k) = ((t k).1 : ℝ) • fanoBasis (t k).2 := by
    rw [← fc_pos hfc, AlgAut.map_imaginaryCross, hi, hj, cross_signed_fano ht']
  have h2 := step 2 (by decide) h01 h0 h1; have h4 := step 4 (by decide) h03 h0 h3
  have h5 := step 5 (by decide) h13 h1 h3
  have h6 : g.restrictImag (fanoBasis 6) = ((t 6).1 : ℝ) • fanoBasis (t 6).2 := by
    rw [show fanoBasis 6 = -imaginaryCross (fanoBasis 2) (fanoBasis 3) by rw [fc23, neg_neg],
      map_neg, AlgAut.map_imaginaryCross, h2, h3, cross_signed_fano h23, Int.cast_neg]
    exact Subtype.ext (by ext <;> simp)
  refine ⟨g, fun k ↦ ?_⟩; fin_cases k; exacts [h0, h1, h2, h3, h4, h5, h6]
private def fanoAut (t : Fin 7 → ℤ × Fin 7) (ht : ValidTable t) : AlgAut :=
  (exists_fanoAut t ht).choose
private lemma fanoAut_rlz {t} (ht : ValidTable t) : Realizes (fanoAut t ht) t :=
  (exists_fanoAut t ht).choose_spec
private abbrev autA : AlgAut := fanoAut tA (by decide)
private abbrev autB : AlgAut := fanoAut tB (by decide)
private abbrev autC : AlgAut := fanoAut tC (by decide)
private abbrev autGam : AlgAut := fanoAut tGam (by decide)
private lemma hAr : Realizes autA tA := fanoAut_rlz _
private lemma hBr : Realizes autB tB := fanoAut_rlz _
private lemma hCr : Realizes autC tC := fanoAut_rlz _
private lemma hGr : Realizes autGam tGam := fanoAut_rlz _
private lemma rlz_one : Realizes 1 (fun k ↦ (1, k)) := fun k ↦ by
  rw [AlgAut.restrictImag_one, LinearIsometryEquiv.coe_one, id_eq, Int.cast_one, one_smul]
private lemma Realizes.mul {g h : AlgAut} {tg th : Fin 7 → ℤ × Fin 7}
    (hg : Realizes g tg) (hh : Realizes h th) : Realizes (g * h) (compT tg th) := fun k ↦ by
  rw [AlgAut.restrictImag_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hh k,
    map_smul, hg, smul_smul, mul_comm, ← Int.cast_mul]; rfl
private lemma Realizes.pow {g : AlgAut} {t : Fin 7 → ℤ × Fin 7} (hg : Realizes g t) (n : ℕ) :
    Realizes (g ^ n) (powT t n) := by
  induction n with | zero => rw [pow_zero]; exact rlz_one | succ n ih => exact ih.mul hg
private lemma eq_of_rlz {g h : AlgAut} {tg th : Fin 7 → ℤ × Fin 7} (hg : Realizes g tg)
    (hh : Realizes h th) (h013 : tg 0 = th 0 ∧ tg 1 = th 1 ∧ tg 3 = th 3) : g = h :=
  algAut_eq_fano (by rw [hg 0, hh 0, h013.1]) (by rw [hg 1, hh 1, h013.2.1])
    (by rw [hg 3, hh 3, h013.2.2])

variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
private lemma fanoV_act {g : AlgAut} {t : Fin 7 → ℤ × Fin 7} (hg : Realizes g t) (k : Fin 7)
    {s : ℤ} {j : Fin 7} (ht : t k = (s, j)) :
    g2ActionV iso g (iso.symm (fanoBasis k)) = (s : ℝ) • iso.symm (fanoBasis j) := by
  rw [g2ActionV_apply, iso.apply_symm_apply, hg k, ht, map_smul]
private lemma fanoV_pos {g : AlgAut} {t : Fin 7 → ℤ × Fin 7} (hg : Realizes g t) (k j : Fin 7)
    (ht : t k = (1, j)) : g2ActionV iso g (iso.symm (fanoBasis k)) = iso.symm (fanoBasis j) := by
  rw [fanoV_act iso hg k ht, Int.cast_one, one_smul]
private lemma fanoV_neg {g : AlgAut} {t : Fin 7 → ℤ × Fin 7} (hg : Realizes g t) (k j : Fin 7)
    (ht : t k = (-1, j)) : g2ActionV iso g (iso.symm (fanoBasis k)) = -iso.symm (fanoBasis j) := by
  rw [fanoV_act iso hg k ht, Int.cast_neg, Int.cast_one, neg_one_smul]
private lemma fanoV_diag {g : AlgAut} {t : Fin 7 → ℤ × Fin 7} (hg : Realizes g t) (k : Fin 7)
    (ht : (t k).2 = k) :
    g2ActionV iso g (iso.symm (fanoBasis k)) = ((t k).1 : ℝ) • iso.symm (fanoBasis k) :=
  fanoV_act iso hg k (Prod.ext rfl ht)
private lemma inner_conjG2_self {g : AlgAut} {A : V →ₗ[ℝ] V} (hA : conjG2 iso g A = A)
    (x y : V) : ⟪A (g2ActionV iso g x), g2ActionV iso g y⟫_ℝ = ⟪A x, y⟫_ℝ := by
  have hc : A (g2ActionV iso g x) = g2ActionV iso g (A x) := by
    conv_lhs => rw [← hA, conjG2_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hc, (g2ActionV iso g).inner_map_map]
private lemma inner_zero_signs {g : AlgAut} {A : V →ₗ[ℝ] V} (hA : conjG2 iso g A = A)
    {x y : V} {sx sy : ℝ} (hx : g2ActionV iso g x = sx • x) (hy : g2ActionV iso g y = sy • y)
    (hxy : sx * sy = -1) : ⟪A x, y⟫_ℝ = 0 := by
  have h := inner_conjG2_self iso hA x y
  rw [hx, hy, map_smul, real_inner_smul_left, real_inner_smul_right,
    show sx * (sy * ⟪A x, y⟫_ℝ) = (sx * sy) * ⟪A x, y⟫_ℝ by ring, hxy, neg_one_mul] at h; linarith
private lemma conjG2_pow_fix {g : AlgAut} {A : V →ₗ[ℝ] V} (hA : conjG2 iso g A = A) (n : ℕ) :
    conjG2 iso (g ^ n) A = A := by
  induction n with | zero => simp | succ n ih => rw [pow_succ', conjG2_mul, ih, hA]
private def avgPow (n : ℕ) (g : AlgAut) (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, conjG2 iso (g ^ k) A
private lemma avgPow_mem {T : Submodule ℝ (V →ₗ[ℝ] V)} (hT : ∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T)
    (n : ℕ) (g : AlgAut) {A : V →ₗ[ℝ] V} (hA : A ∈ T) : avgPow iso n g A ∈ T :=
  T.smul_mem _ (T.sum_mem fun _ _ ↦ hT _ A hA)
private lemma conjG2_sum (g : AlgAut) (s : Finset ℕ) (f : ℕ → V →ₗ[ℝ] V) :
    conjG2 iso g (∑ i ∈ s, f i) = ∑ i ∈ s, conjG2 iso g (f i) := by ext v; simp [conjG2_apply]
private lemma avgPow_fix {n : ℕ} (hn : 0 < n) {g : AlgAut} (hg : g ^ n = 1) (A : V →ₗ[ℝ] V) :
    conjG2 iso g (avgPow iso n g A) = avgPow iso n g A := by
  rcases n with _ | m; · omega
  simp only [avgPow, conjG2_smul, conjG2_sum]; congr 1; simp_rw [← conjG2_mul, ← pow_succ']
  rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, hg, add_comm]
private lemma conjG2_avgPow_comm (n : ℕ) {g h : AlgAut} (hgh : g * h = h * g) {A : V →ₗ[ℝ] V}
    (hg : conjG2 iso g A = A) : conjG2 iso g (avgPow iso n h A) = avgPow iso n h A := by
  have hp (k : ℕ) : g * h ^ k = h ^ k * g := by
    induction k with
    | zero => simp | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hgh, ← mul_assoc]
  simp only [avgPow, conjG2_smul, conjG2_sum]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← conjG2_mul, hp, conjG2_mul, hg]
private lemma inner_avgPow {n : ℕ} (hn : (n : ℝ) ≠ 0) {g : AlgAut} {x y : V} {sx sy : ℝ}
    (hx : g2ActionV iso g x = sx • x) (hy : g2ActionV iso g y = sy • y) (hxy : sx * sy = 1)
    (A : V →ₗ[ℝ] V) : ⟪avgPow iso n g A x, y⟫_ℝ = ⟪A x, y⟫_ℝ := by
  have hinv {z : V} {s : ℝ} (hs : s ≠ 0) (hz : g2ActionV iso g z = s • z) :
      (g2ActionV iso g).symm z = s⁻¹ • z := (g2ActionV iso g).symm_apply_eq.mpr
    (by rw [map_smul, hz, smul_smul, inv_mul_cancel₀ hs, one_smul])
  have hst (X : V →ₗ[ℝ] V) : ⟪conjG2 iso g X x, y⟫_ℝ = ⟪X x, y⟫_ℝ := by
    rw [conjG2_inner, hinv (left_ne_zero_of_mul_eq_one hxy) hx,
      hinv (right_ne_zero_of_mul_eq_one hxy) hy, map_smul, real_inner_smul_left,
      real_inner_smul_right, show sx⁻¹ * (sy⁻¹ * ⟪X x, y⟫_ℝ) = (sx * sy)⁻¹ * ⟪X x, y⟫_ℝ by ring,
      hxy, inv_one, one_mul]
  have hp (k : ℕ) : ⟪conjG2 iso (g ^ k) A x, y⟫_ℝ = ⟪A x, y⟫_ℝ := by
    induction k with | zero => simp | succ k ih => rw [pow_succ', conjG2_mul, hst, ih]
  simp only [avgPow, LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left, sum_inner,
    hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ hn, one_mul]
private lemma irr_map_tensorOfEnd (S : Submodule ℝ (V →ₗ[ℝ] V)) {A₀ : V →ₗ[ℝ] V} (hA₀S : A₀ ∈ S)
    (hA₀ : A₀ ≠ 0) (hinv : ∀ g, ∀ A ∈ S, conjG2 iso g A ∈ S)
    (hirr : ∀ T ≤ S, (∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T) → T = ⊥ ∨ T = S) :
    IsG2Irreducible iso (Submodule.map (tensorOfEndLM iso) S) := by
  refine irr_of_mem iso _ (fun hb ↦ hA₀ (tensorOfEnd_injective iso
      (((Submodule.mem_bot ℝ).mp (hb ▸ ⟨A₀, hA₀S, tensorOfEndLM_apply iso A₀⟩)).trans
        (tensorOfEnd_zero iso).symm)))
    (by rintro g _ ⟨A, hA, rfl⟩; exact ⟨conjG2 iso g A, hinv g A hA,
      by simp only [tensorOfEndLM_apply, diagAction_tensorOfEnd_eq_conjG2]⟩) fun T hT hTinv ↦ ?_
  rcases hirr (T.comap (tensorOfEndLM iso) ⊓ S) inf_le_right (fun g A ⟨hAT, hAS⟩ ↦
      ⟨by simpa [← diagAction_tensorOfEnd_eq_conjG2] using hTinv g _ hAT, hinv g A hAS⟩)
    with hb | ht
  · left; rw [eq_bot_iff]; intro w hwT; obtain ⟨A, hAS, rfl⟩ := hT hwT
    rw [(Submodule.mem_bot ℝ).mp (hb ▸ ⟨hwT, hAS⟩ : A ∈ _), tensorOfEndLM_apply,
      tensorOfEnd_zero]; rfl
  · right; refine le_antisymm hT ?_; rintro _ ⟨A, hAS, rfl⟩
    exact (ht.symm ▸ (hAS : A ∈ S) : A ∈ T.comap (tensorOfEndLM iso) ⊓ S).1
private lemma schur_of_irr_fixed {S : Submodule ℝ (V →ₗ[ℝ] V)}
    (hS : ∀ g, ∀ A ∈ S, conjG2 iso g A ∈ S)
    (hirr : ∀ T ≤ S, (∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T) → T = ⊥ ∨ T = S) (F : S →ₗ[ℝ] S)
    (hF : ∀ g (A : S), (F ⟨conjG2 iso g A.1, hS g A.1 A.2⟩).1 = conjG2 iso g (F A).1)
    {A₀ : S} (hA₀ : A₀.1 ≠ 0) {c : ℝ} (hFA₀ : F A₀ = c • A₀) : F = c • LinearMap.id := by
  let K := Submodule.map S.subtype (LinearMap.ker (F - c • LinearMap.id))
  have hKinv : ∀ g, ∀ A ∈ K, conjG2 iso g A ∈ K := by
    rintro g _ ⟨X, hX, rfl⟩
    refine ⟨⟨conjG2 iso g X.1, hS g X.1 X.2⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
    have hk : (F X).1 - c • X.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hX)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_sub,
      SetLike.val_smul, ZeroMemClass.coe_zero, hF g X, ← conjG2_smul, ← conjG2_sub, hk, conjG2_zero]
  have hA₀K : A₀.1 ∈ K := ⟨A₀, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hFA₀), rfl⟩
  have hKS : K = S := (hirr K (fun _ ⟨X, _, hX⟩ ↦ hX ▸ X.2) hKinv).resolve_left
    fun hb ↦ hA₀ ((Submodule.mem_bot ℝ).mp (hb ▸ hA₀K))
  refine LinearMap.ext fun A ↦ ?_; obtain ⟨X, hXK, hXA⟩ := (hKS.symm ▸ A.2 : A.1 ∈ K)
  rw [← Subtype.ext hXA]; exact sub_eq_zero.mp (LinearMap.mem_ker.mp hXK)
end PrivateFano

/-! ### Irreducibility and Schur's lemma on $\mathbf{27} \cong S^2_0 V$ -/

section Private27
private lemma trace_id_7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    LinearMap.trace ℝ V (LinearMap.id : V →ₗ[ℝ] V) = 7 := by
  let e := fanoBasis.map iso.symm; rw [LinearMap.trace_eq_sum_inner _ e]; simp [e.orthonormal.1]
private def rankOneEnd (a b : V) : V →ₗ[ℝ] V := (innerₛₗ ℝ a).smulRight b
private lemma trace_rankOneEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (a b : V) :
    LinearMap.trace ℝ V (rankOneEnd a b) = ⟪a, b⟫_ℝ := by
  let e := fanoBasis.map iso.symm; rw [LinearMap.trace_eq_sum_inner _ e]
  change ∑ i : Fin 7, ⟪e i, ⟪a, e i⟫_ℝ • b⟫_ℝ = ⟪a, b⟫_ℝ
  simp_rw [real_inner_smul_right]; rw [e.sum_inner_mul_inner]
private def symmRankOne (u : V) : V →ₗ[ℝ] V := rankOneEnd u u - (1 / 7 : ℝ) • LinearMap.id
private lemma symmRankOne_apply (u x : V) :
    symmRankOne u x = ⟪u, x⟫_ℝ • u - (1 / 7 : ℝ) • x := rfl
private lemma ext_basis7 {e : OrthonormalBasis (Fin 7) ℝ V} {A B : V →ₗ[ℝ] V}
    (h : ∀ i : Fin 7, A (e i) = B (e i)) : A = B :=
  e.toBasis.ext fun i ↦ by simpa only [OrthonormalBasis.coe_toBasis] using h i

variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
private lemma conjG2_rankOneEnd (g : AlgAut) (a b : V) :
    conjG2 iso g (rankOneEnd a b) = rankOneEnd (g2ActionV iso g a) (g2ActionV iso g b) := by
  ext x; rw [conjG2_apply]
  change g2ActionV iso g (⟪a, (g2ActionV iso g).symm x⟫_ℝ • b) =
    ⟪g2ActionV iso g a, x⟫_ℝ • g2ActionV iso g b
  rw [map_smul, ← (g2ActionV iso g).apply_symm_apply x, (g2ActionV iso g).inner_map_map,
    (g2ActionV iso g).apply_symm_apply]
include iso in
private lemma symmRankOne_mem {u : V} (hu : ‖u‖ = 1) : symmRankOne u ∈ symmTracelessEnd V := by
  refine mem_symmTracelessEnd_iff.mpr ⟨fun x y ↦ by
    simp only [symmRankOne_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u x]; ring, ?_⟩
  simp only [symmRankOne, map_sub, map_smul, trace_rankOneEnd iso, trace_id_7 iso,
    real_inner_self_eq_norm_sq, hu, one_pow, smul_eq_mul]; norm_num
private lemma symmRankOne_fano0_ne_zero : symmRankOne (iso.symm (fanoBasis 0)) ≠ 0 := fun hsz ↦ by
  have hv := congrArg (⟪· (iso.symm (fanoBasis 0)), iso.symm (fanoBasis 0)⟫_ℝ) hsz
  rw [symmRankOne_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_fanoV, one_pow, LinearMap.zero_apply, inner_zero_left] at hv
  norm_num at hv
private lemma conjG2_symmRankOne (g : AlgAut) (u : V) :
    conjG2 iso g (symmRankOne u) = symmRankOne (g2ActionV iso g u) := by
  simp only [symmRankOne, conjG2_sub, conjG2_smul, conjG2_id, conjG2_rankOneEnd]
private lemma off_diag_zero_27 {B : V →ₗ[ℝ] V} (hs : B.IsSymmetric)
    (hA : conjG2 iso autA B = B) (hB : conjG2 iso autB B = B) {i j : Fin 7} (hij : i ≠ j) :
    ⟪B (iso.symm (fanoBasis i)), iso.symm (fanoBasis j)⟫_ℝ = 0 := by
  have hfA2 (k : Fin 7) := fanoV_diag iso (hAr.pow 2) k (by revert k; decide)
  have hfB2 (k : Fin 7) := fanoV_diag iso (hBr.pow 2) k (by revert k; decide)
  by_cases c1 : (powT tA 2 i).1 * (powT tA 2 j).1 = -1
  · exact inner_zero_signs iso (conjG2_pow_fix iso hA 2) (hfA2 i) (hfA2 j) (by exact_mod_cast c1)
  by_cases c2 : (powT tB 2 i).1 * (powT tB 2 j).1 = -1
  · exact inner_zero_signs iso (conjG2_pow_fix iso hB 2) (hfB2 i) (hfB2 j) (by exact_mod_cast c2)
  have hpair {g : AlgAut} (hg : conjG2 iso g B = B) {a b : Fin 7}
      (ha : g2ActionV iso g (iso.symm (fanoBasis a)) = iso.symm (fanoBasis b))
      (hb : g2ActionV iso g (iso.symm (fanoBasis b)) = -iso.symm (fanoBasis a)) :
      ⟪B (iso.symm (fanoBasis a)), iso.symm (fanoBasis b)⟫_ℝ = 0 ∧
      ⟪B (iso.symm (fanoBasis b)), iso.symm (fanoBasis a)⟫_ℝ = 0 := by
    have h := inner_conjG2_self iso hg (iso.symm (fanoBasis a)) (iso.symm (fanoBasis b))
    rw [ha, hb, inner_neg_right, hs, real_inner_comm] at h
    have h0 : ⟪B (iso.symm (fanoBasis a)), iso.symm (fanoBasis b)⟫_ℝ = 0 := by linarith
    exact ⟨h0, by rw [hs, real_inner_comm]; exact h0⟩
  have h12 := hpair hA (fanoV_pos iso hAr 1 2 rfl) (fanoV_neg iso hAr 2 1 rfl)
  have h34 := hpair hB (fanoV_pos iso hBr 3 4 rfl) (fanoV_neg iso hBr 4 3 rfl)
  have h56 := hpair hB (fanoV_pos iso hBr 6 5 rfl) (fanoV_neg iso hBr 5 6 rfl)
  rcases same_block_27 hij c1 c2 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h12.1, h12.2, h34.1, h34.2, h56.2, h56.1]
private lemma symmTraceless_eq_smul_fano0 {B : V →ₗ[ℝ] V} (hB : B ∈ symmTracelessEnd V)
    (hA : conjG2 iso autA B = B) (hB' : conjG2 iso autB B = B) (hC : conjG2 iso autC B = B) :
    B = ((7 / 6 : ℝ) * ⟪B (iso.symm (fanoBasis 0)), iso.symm (fanoBasis 0)⟫_ℝ) •
      symmRankOne (iso.symm (fanoBasis 0)) := by
  obtain ⟨hBsym, hBtr⟩ := mem_symmTracelessEnd_iff.mp hB
  let e := fanoBasis.map iso.symm; have he (k : Fin 7) : e k = iso.symm (fanoBasis k) := rfl
  let d : Fin 7 → ℝ := fun k ↦ ⟪B (e k), e k⟫_ℝ
  have hd_eq (k : Fin 7) : B (e k) = d k • e k := by
    conv_lhs => rw [← e.sum_repr' (B (e k))]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [real_inner_comm, he k, he j, off_diag_zero_27 iso hBsym hA hB' hjk.symm, zero_smul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), real_inner_comm]
  have hs {g : AlgAut} (hg : conjG2 iso g B = B) {a b : Fin 7} (hab : g2ActionV iso g (e a) = e b) :
      d a = d b := by simpa [d, hab] using (inner_conjG2_self iso hg (e a) (e a)).symm
  have hd12 := (hs hA (fanoV_pos iso hAr 1 2 rfl)).symm
  have hd34 := (hs hB' (fanoV_pos iso hBr 3 4 rfl)).symm
  have hd56 := hs hA (fanoV_pos iso hAr 6 5 rfl)
  have hd13 := (hs hC (fanoV_pos iso hCr 1 3 rfl)).symm
  have hd35 := (hs hC (fanoV_pos iso hCr 3 5 rfl)).symm
  have htr : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 = 0 := by
    rw [LinearMap.trace_eq_sum_inner B e, Fin.sum_univ_seven] at hBtr
    simpa only [d, real_inner_comm (e _)] using hBtr
  have hdk (k : Fin 7) : d k = if k = 0 then d 0 else -(1 / 6 : ℝ) * d 0 := by
    fin_cases k <;> simp <;> linarith
  refine ext_basis7 (e := e) fun k ↦ ?_
  rw [LinearMap.smul_apply, ← he 0, symmRankOne_apply, orthonormal_iff_ite.1 e.orthonormal,
    hd_eq k, hdk k]
  by_cases hk : k = 0 <;> simp [hk, eq_comm (a := (0 : Fin 7)) (b := k)] <;>
    dsimp only [d] <;> module
private lemma symmTraceless_avg_fano0 {T : Submodule ℝ (V →ₗ[ℝ] V)}
    (hT : ∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T) {A : V →ₗ[ℝ] V} (hAT : A ∈ T)
    (hAS : A ∈ symmTracelessEnd V) : ((7 / 6 : ℝ) *
      ⟪A (iso.symm (fanoBasis 0)), iso.symm (fanoBasis 0)⟫_ℝ) •
        symmRankOne (iso.symm (fanoBasis 0)) ∈ T := by
  let e0 := iso.symm (fanoBasis 0)
  have he0 {g : AlgAut} {t} (hg : Realizes g t) (ht : t 0 = (1, 0)) :
      g2ActionV iso g e0 = (1 : ℝ) • e0 := by rw [one_smul]; exact fanoV_pos iso hg 0 0 ht
  let B₁ := avgPow iso 4 autA A; let B₂ := avgPow iso 4 autB B₁; let B₃ := avgPow iso 3 autC B₂
  have hB₁A := avgPow_fix iso (by norm_num) (eq_of_rlz (hAr.pow 4) rlz_one (by decide)) A
  have hB₂B := avgPow_fix iso (by norm_num) (eq_of_rlz (hBr.pow 4) rlz_one (by decide)) B₁
  have hB₂A := conjG2_avgPow_comm iso 4 (eq_of_rlz (hAr.mul hBr) (hBr.mul hAr) (by decide)) hB₁A
  have hB₃C := avgPow_fix iso (by norm_num) (eq_of_rlz (hCr.pow 3) rlz_one (by decide)) B₂
  have hexp : B₃ = (3 : ℝ)⁻¹ • (B₂ + conjG2 iso autC B₂ + conjG2 iso (autC ^ 2) B₂) := by
    simp only [B₃, avgPow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      conjG2_one, pow_one, Nat.cast_ofNat]
  have hB₃A : conjG2 iso autA B₃ = B₃ := by
    rw [hexp, conjG2_smul, conjG2_add, conjG2_add, hB₂A, ← conjG2_mul, ← conjG2_mul,
      eq_of_rlz (hAr.mul hCr) (hCr.mul (hBr.pow 3)) (by decide),
      eq_of_rlz (hAr.mul (hCr.pow 2)) ((hCr.pow 2).mul ((hAr.pow 3).mul hBr)) (by decide),
      conjG2_mul, conjG2_mul, conjG2_pow_fix iso hB₂B 3, conjG2_mul, hB₂B,
      conjG2_pow_fix iso hB₂A 3]
  have hB₃B : conjG2 iso autB B₃ = B₃ := by
    rw [hexp, conjG2_smul, conjG2_add, conjG2_add, hB₂B, ← conjG2_mul, ← conjG2_mul,
      eq_of_rlz (hBr.mul hCr) (hCr.mul (hAr.mul (hBr.pow 3))) (by decide),
      eq_of_rlz (hBr.mul (hCr.pow 2)) ((hCr.pow 2).mul (hAr.pow 3)) (by decide),
      conjG2_mul, conjG2_mul, conjG2_pow_fix iso hB₂B 3, hB₂A, conjG2_mul,
      conjG2_pow_fix iso hB₂A 3]
  have h00 : ⟪B₃ e0, e0⟫_ℝ = ⟪A e0, e0⟫_ℝ := by
    rw [inner_avgPow iso (by norm_num) (he0 hCr rfl) (he0 hCr rfl) (mul_one 1),
      inner_avgPow iso (by norm_num) (he0 hBr rfl) (he0 hBr rfl) (mul_one 1),
      inner_avgPow iso (by norm_num) (he0 hAr rfl) (he0 hAr rfl) (mul_one 1)]
  rw [← h00, ← symmTraceless_eq_smul_fano0 iso (avgPow_mem iso (conjG2_mem_symmTracelessEnd iso)
    3 autC (avgPow_mem iso (conjG2_mem_symmTracelessEnd iso) 4 autB
      (avgPow_mem iso (conjG2_mem_symmTracelessEnd iso) 4 autA hAS))) hB₃A hB₃B hB₃C]
  exact avgPow_mem iso hT 3 autC (avgPow_mem iso hT 4 autB (avgPow_mem iso hT 4 autA hAT))
private lemma symmTraceless_irr (T : Submodule ℝ (V →ₗ[ℝ] V)) (hTS : T ≤ symmTracelessEnd V)
    (hTinv : ∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T) : T = ⊥ ∨ T = symmTracelessEnd V := by
  by_cases hTbot : T = ⊥; · exact Or.inl hTbot
  right; refine le_antisymm hTS fun C hC ↦ ?_
  obtain ⟨A, hAT, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTbot
  have hAS := hTS hAT; obtain ⟨hAsym, _⟩ := mem_symmTracelessEnd_iff.mp hAS
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  let f := hAsym.eigenvectorBasis (finrank_eq_seven iso)
  obtain ⟨i₀, hAuu⟩ : ∃ i : Fin 7, ⟪A (f i), f i⟫_ℝ ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hA0; refine ext_basis7 (e := f) fun i ↦ ?_
    have hfi := hAsym.apply_eigenvectorBasis (finrank_eq_seven iso) i; have hi := hcon i
    rw [hfi, real_inner_smul_left, real_inner_self_eq_norm_sq, f.orthonormal.1 i, one_pow,
      mul_one] at hi; dsimp only [f]; rw [hfi, hi, zero_smul, LinearMap.zero_apply]
  let e0 := iso.symm (fanoBasis 0)
  obtain ⟨g, hg⟩ := exists_g2V_eq iso ((f.orthonormal.1 i₀).trans (norm_fanoV iso 0).symm)
  have hcoeff : ((7 / 6 : ℝ) * ⟪conjG2 iso g A e0, e0⟫_ℝ) ≠ 0 := by
    rw [conjG2_inner, (g2ActionV iso g).symm_apply_eq.mpr hg.symm]
    exact mul_ne_zero (by norm_num) hAuu
  have he0T : symmRankOne e0 ∈ T := (inv_smul_smul₀ hcoeff (symmRankOne e0)) ▸ T.smul_mem _
    (symmTraceless_avg_fano0 iso hTinv (hTinv g A hAT) (conjG2_mem_symmTracelessEnd iso g hAS))
  obtain ⟨hCsym, hCtr⟩ := mem_symmTracelessEnd_iff.mp hC
  let f' := hCsym.eigenvectorBasis (finrank_eq_seven iso)
  let ν := hCsym.eigenvalues (finrank_eq_seven iso)
  have htr : ∑ i : Fin 7, ν i = 0 := by
    rw [LinearMap.trace_eq_sum_inner C f'] at hCtr
    simpa [f', ν, hCsym.apply_eigenvectorBasis (finrank_eq_seven iso), real_inner_smul_right,
      f'.orthonormal.1] using hCtr
  have hCeq : C = ∑ i : Fin 7, ν i • symmRankOne (f' i) := by
    refine ext_basis7 (e := f') fun j ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, symmRankOne_apply,
      orthonormal_iff_ite.1 f'.orthonormal, ite_smul, one_smul, zero_smul, smul_sub,
      Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_smul, htr, zero_smul, sub_zero]; dsimp only [f', ν]
    rw [hCsym.apply_eigenvectorBasis (finrank_eq_seven iso) j, RCLike.ofReal_real_eq_id, id_eq]
  rw [hCeq]; refine T.sum_mem fun i _ ↦ T.smul_mem (ν i) ?_
  obtain ⟨γ, hγ⟩ := exists_g2V_eq iso ((norm_fanoV iso 0).trans (f'.orthonormal.1 i).symm)
  have h := hTinv γ _ he0T; rw [conjG2_symmRankOne, hγ] at h; exact h
private lemma symmTraceless_schur (F : symmTracelessEnd V →ₗ[ℝ] symmTracelessEnd V)
    (hF : ∀ g (A : symmTracelessEnd V),
      (F ⟨conjG2 iso g A.1, conjG2_mem_symmTracelessEnd iso g A.2⟩).1 = conjG2 iso g (F A).1) :
    ∃ c : ℝ, F = c • LinearMap.id := by
  let S0 : symmTracelessEnd V :=
    ⟨symmRankOne (iso.symm (fanoBasis 0)), symmRankOne_mem iso (norm_fanoV iso 0)⟩
  have hfix (g : AlgAut) (hg : g.restrictImag (fanoBasis 0) = fanoBasis 0) :
      conjG2 iso g (F S0).1 = (F S0).1 := by
    have hS : conjG2 iso g S0.1 = S0.1 := by
      simp only [S0, conjG2_symmRankOne, g2ActionV_apply, iso.apply_symm_apply, hg]
    rw [← hF g S0, show (⟨conjG2 iso g S0.1, conjG2_mem_symmTracelessEnd iso g S0.2⟩ :
      symmTracelessEnd V) = S0 from Subtype.ext hS]
  exact ⟨_, schur_of_irr_fixed iso (fun g _ ↦ conjG2_mem_symmTracelessEnd iso g)
    (symmTraceless_irr iso) F hF (symmRankOne_fano0_ne_zero iso)
    (Subtype.ext (symmTraceless_eq_smul_fano0 iso (F S0).2 (hfix autA (by rw [hAr 0]; simp [tA]))
      (hfix autB (by rw [hBr 0]; simp [tB])) (hfix autC (by rw [hCr 0]; simp [tC]))))⟩
end Private27

/-- The $27$-dimensional summand $\mathbf{27} \subset W$ is $G_2$-irreducible. -/
theorem g2Rep27_isIrreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    IsG2Irreducible iso (g2Rep27 iso) := by
  rw [show g2Rep27 iso = Submodule.map (tensorOfEndLM iso) (symmTracelessEnd V) by
    ext w; simp [mem_g2Rep27_iff iso, eq_comm]]
  exact irr_map_tensorOfEnd iso (symmTracelessEnd V) (symmRankOne_mem iso (norm_fanoV iso 0))
    (symmRankOne_fano0_ne_zero iso) (fun g _ h ↦ conjG2_mem_symmTracelessEnd iso g h)
    (symmTraceless_irr iso)

/-! ### Irreducibility and Schur's lemma on $\mathbf{14} \cong \mathfrak{g}_2$ -/

section Private14
variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
private def g2Gen (a b : V) : V →ₗ[ℝ] V :=
  (rankOneEnd a b - rankOneEnd b a) - (1 / 3 : ℝ) • crossEnd iso (crossEnd iso a b)
private lemma g2Gen_apply (a b x : V) : g2Gen iso a b x =
    ⟪a, x⟫_ℝ • b - ⟪b, x⟫_ℝ • a - (1 / 3 : ℝ) • crossEnd iso (crossEnd iso a b) x := rfl
private lemma g2Gen_neg_neg (a b : V) : g2Gen iso (-a) (-b) = g2Gen iso a b := by
  ext x; simp only [g2Gen_apply, inner_neg_left, smul_neg, neg_smul, neg_neg, crossEnd_apply,
    map_neg, imaginaryCross_neg_left]
private lemma conjG2_g2Gen (g : AlgAut) (a b : V) :
    conjG2 iso g (g2Gen iso a b) = g2Gen iso (g2ActionV iso g a) (g2ActionV iso g b) := by
  simp only [g2Gen, conjG2_sub, conjG2_smul, conjG2_rankOneEnd, conjG2_crossEnd]
  rw [g2ActionV_crossEnd]
private lemma crossContract_rankOneEnd (a b : V) :
    crossContract iso (rankOneEnd a b) = crossEnd iso a b := by
  let e := fanoBasis.map iso.symm
  rw [crossContract_eq_sum_of_basis iso e, Finset.sum_congr rfl fun i _ ↦ by
    change crossEnd iso (e i) (⟪a, e i⟫_ℝ • b) = _
    rw [map_smul, real_inner_comm (e i) a, ← LinearMap.smul_apply, ← crossEnd_smul_left,
      ← crossEndLM_apply], ← LinearMap.sum_apply, ← map_sum, e.sum_repr' a, crossEndLM_apply]
private lemma g2Gen_mem (a b : V) : g2Gen iso a b ∈ g2SubalgebraEnd iso := by
  refine (mem_g2SubalgebraEnd_iff iso).mpr ⟨(skewEnd V).sub_mem (mem_skewEnd_iff.mpr fun x y ↦ ?_)
    ((skewEnd V).smul_mem _ (mem_skewEnd_iff.mpr (inner_crossEnd_skew iso _))), ?_⟩
  · change ⟪⟪a, x⟫_ℝ • b - ⟪b, x⟫_ℝ • a, y⟫_ℝ = -⟪x, ⟪a, y⟫_ℝ • b - ⟪b, y⟫_ℝ • a⟫_ℝ
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a x, real_inner_comm b x]; ring
  · simp only [g2Gen, map_sub, map_smul, crossContract_rankOneEnd, crossContract_crossEnd,
      crossEnd_swap iso b a, sub_neg_eq_add]; module
private lemma inner_g2Gen_ortho {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ⟪g2Gen iso a b a, b⟫_ℝ = 2 / 3 := by
  rw [g2Gen_apply, real_inner_self_eq_norm_sq, ha, one_pow, one_smul, real_inner_comm a b, hab,
    zero_smul, sub_zero, crossEnd_swap iso (crossEnd iso a b) a, crossEnd_comp_crossEnd, ha,
    one_pow, one_smul, hab, zero_smul, zero_sub, neg_neg, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hb, one_pow, mul_one]; norm_num
private lemma g2Gen_fano01_ne_zero :
    g2Gen iso (iso.symm (fanoBasis 0)) (iso.symm (fanoBasis 1)) ≠ 0 := fun hz ↦ by
  have hv := congrArg (⟪· (iso.symm (fanoBasis 0)), iso.symm (fanoBasis 1)⟫_ℝ) hz
  rw [inner_g2Gen_ortho iso (norm_fanoV iso 0) (norm_fanoV iso 1)
    (inner_fanoV iso (by decide)), LinearMap.zero_apply, inner_zero_left] at hv; norm_num at hv
private lemma g2SubalgebraEnd_eq_sum_g2Gen {A : V →ₗ[ℝ] V} (hA : A ∈ g2SubalgebraEnd iso) :
    A = (1 / 2 : ℝ) • ∑ i : Fin 7, ∑ j : Fin 7,
      ⟪A (iso.symm (fanoBasis i)), iso.symm (fanoBasis j)⟫_ℝ •
        g2Gen iso (iso.symm (fanoBasis i)) (iso.symm (fanoBasis j)) := by
  let e := fanoBasis.map iso.symm; have he (k : Fin 7) : e k = iso.symm (fanoBasis k) := rfl
  have horth := orthonormal_iff_ite.1 e.orthonormal
  obtain ⟨hAskew, hAcc⟩ := (mem_g2SubalgebraEnd_iff iso).mp hA
  refine ext_basis7 (e := e) fun k ↦ ?_
  have h1 : ∑ i : Fin 7, ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ • (⟪e i, e k⟫_ℝ • e j) = A (e k) := by
    rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [horth i k, ite_eq_right_iff.mpr fun h ↦ absurd h hik, zero_smul, smul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [horth k k, ↓reduceIte, one_smul]; conv_rhs => rw [← e.sum_repr' (A (e k))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  have h2 : ∑ i : Fin 7, ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ • (⟪e j, e k⟫_ℝ • e i) = -A (e k) := by
    have hi (i : Fin 7) : ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ • (⟪e j, e k⟫_ℝ • e i) =
        -(⟪e i, A (e k)⟫_ℝ • e i) := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [horth j k, ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_smul, smul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
        horth k k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul,
        mem_skewEnd_iff.mp hAskew (e i) (e k), neg_smul]
    simp_rw [hi, Finset.sum_neg_distrib, e.sum_repr' (A (e k))]
  have h3 : (∑ i : Fin 7, ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ •
      crossEndLM iso (crossEnd iso (e i) (e j))) = 0 := by
    have hi (i : Fin 7) : ∑ j : Fin 7, ⟪A (e i), e j⟫_ℝ •
        crossEndLM iso (crossEnd iso (e i) (e j)) =
        crossEndLM iso (crossEnd iso (e i) (A (e i))) := by
      simp_rw [← map_smul, ← map_sum, crossEndLM_apply]
      congr 2; nth_rw 2 [← e.sum_repr' (A (e i))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    simp_rw [hi, ← map_sum, crossEndLM_apply, ← crossContract_eq_sum_of_basis iso e A, hAcc,
      crossEnd_zero_left]
  have h3k := LinearMap.congr_fun h3 (e k)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, crossEndLM_apply,
    LinearMap.zero_apply] at h3k
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, g2Gen_apply, ← he, smul_sub,
    Finset.sum_sub_distrib, smul_comm (_ : ℝ) (1 / 3 : ℝ), ← Finset.smul_sum]
  rw [h1, h2, h3k]; module
private lemma g2Subalgebra_eq_smul_gen01 {B : V →ₗ[ℝ] V} (hBs : B ∈ g2SubalgebraEnd iso)
    (hB : conjG2 iso autB B = B) (hG : conjG2 iso autGam B = B) :
    B = ((3 / 2 : ℝ) * ⟪B (iso.symm (fanoBasis 0)), iso.symm (fanoBasis 1)⟫_ℝ) •
      g2Gen iso (iso.symm (fanoBasis 0)) (iso.symm (fanoBasis 1)) := by
  let e := fanoBasis.map iso.symm; have he (k : Fin 7) : e k = iso.symm (fanoBasis k) := rfl
  let D := B - ((3 / 2 : ℝ) * ⟪B (e 0), e 1⟫_ℝ) • g2Gen iso (e 0) (e 1)
  obtain ⟨hDskew, hDcc⟩ := (mem_g2SubalgebraEnd_iff iso).mp ((g2SubalgebraEnd iso).sub_mem hBs
    ((g2SubalgebraEnd iso).smul_mem _ (g2Gen_mem iso (e 0) (e 1))))
  have hDsk := mem_skewEnd_iff.mp hDskew
  have hDB : conjG2 iso autB D = D := by simp only [D, conjG2_sub, conjG2_smul, hB, conjG2_g2Gen,
    he, fanoV_pos iso hBr 0 0 rfl, fanoV_pos iso hBr 1 1 rfl]
  have hDG : conjG2 iso autGam D = D := by
    simp only [D, conjG2_sub, conjG2_smul, hG, conjG2_g2Gen, he]
    rw [fanoV_neg iso hGr 0 0 rfl, fanoV_neg iso hGr 1 1 rfl, g2Gen_neg_neg]
  have hD01 : ⟪D (e 0), e 1⟫_ℝ = 0 := by simp only [D, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_left, real_inner_smul_left, inner_g2Gen_ortho iso (e.orthonormal.1 0)
      (e.orthonormal.1 1) (inner_fanoV iso (by decide))]; ring
  have h45 : ⟪D (e 4), e 5⟫_ℝ = ⟪D (e 3), e 6⟫_ℝ := by
    have h := inner_conjG2_self iso hDB (e 3) (e 6)
    rwa [he 3, he 6, fanoV_pos iso hBr 3 4 rfl, fanoV_pos iso hBr 6 5 rfl] at h
  have hskew {i j : Fin 7} : ⟪D (e i), e j⟫_ℝ = -⟪D (e j), e i⟫_ℝ := by
    rw [hDsk (e i) (e j), real_inner_comm]
  have hfB2 (k : Fin 7) : g2ActionV iso (autB ^ 2) (e k) = ((powT tB 2 k).1 : ℝ) • e k := by
    rw [he]; exact fanoV_diag iso (hBr.pow 2) k (by revert k; decide)
  have hfG (k : Fin 7) : g2ActionV iso autGam (e k) = ((tGam k).1 : ℝ) • e k := by
    rw [he]; exact fanoV_diag iso hGr k (by revert k; decide)
  have hzero {i j : Fin 7} (hp : (i, j) ∉ S14) : ⟪D (e i), e j⟫_ℝ = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · linarith [hDsk (e i) (e i), real_inner_comm (e i) (D (e i))]
    by_cases h01 : i = 0 ∧ j = 1; · rcases h01 with ⟨rfl, rfl⟩; exact hD01
    by_cases h10 : i = 1 ∧ j = 0; · rcases h10 with ⟨rfl, rfl⟩; rw [hskew, hD01, neg_zero]
    by_cases c1 : (powT tB 2 i).1 * (powT tB 2 j).1 = -1
    · exact inner_zero_signs iso (conjG2_pow_fix iso hDB 2) (hfB2 i) (hfB2 j) (by exact_mod_cast c1)
    by_cases c2 : (tGam i).1 * (tGam j).1 = -1
    · exact inner_zero_signs iso hDG (hfG i) (hfG j) (by exact_mod_cast c2)
    rcases surv_pair_14 hij c1 c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    exacts [absurd ⟨rfl, rfl⟩ h01, absurd ⟨rfl, rfl⟩ h10, absurd h' hp]
  let d : ℝ := ⟪D (e 3), e 6⟫_ℝ
  have hsgn : g2TripleSign 2 3 6 = -1 ∧ g2TripleSign 2 6 3 = 1 ∧
      g2TripleSign 2 4 5 = -1 ∧ g2TripleSign 2 5 4 = 1 := by decide
  have hcc : ∑ i : Fin 7, ∑ j : Fin 7, ⟪D (e i), e j⟫_ℝ * (g2TripleSign 2 i j : ℝ) = 0 := by
    have h0 : ⟪crossContract iso D, e 2⟫_ℝ = 0 := by rw [hDcc, inner_zero_left]
    rw [inner_crossContract iso e D (e 2)] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h0
    conv_lhs => rw [← e.sum_repr' (D (e i))]; rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (e j) (D (e i))]
    simp_rw [he]; rw [crossEnd_apply, iso.symm.inner_map_map]; simp_rw [iso.apply_symm_apply]
    rw [Submodule.coe_inner, coe_imaginaryCross, inner_eq_imaginaryForm_of_mem (fanoBasis j).2,
      ← associativeForm_apply, associativeForm_fanoBasis, mul_comm]
  have hS14 {i j : Fin 7} (hp : (i, j) ∈ S14) :
      ⟪D (e i), e j⟫_ℝ * (g2TripleSign 2 i j : ℝ) = -d ∧ (g2TripleSign 2 i j : ℝ) ≠ 0 := by
    rcases (by simpa [S14] using hp :
        i = 3 ∧ j = 6 ∨ i = 6 ∧ j = 3 ∨ i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 4) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hsgn, d, h45, hskew (i := 6) (j := 3), hskew (i := 5) (j := 4)]
  have hterm (i j : Fin 7) : ⟪D (e i), e j⟫_ℝ * (g2TripleSign 2 i j : ℝ) =
      ((if (i, j) ∈ S14 then (-1 : ℤ) else 0 : ℤ) : ℝ) * d := by
    by_cases hp : (i, j) ∈ S14
    · simp [hp, (hS14 hp).1]
    · simp [hp, hzero hp]
  simp_rw [hterm, ← Finset.sum_mul, ← Int.cast_sum, show (∑ i : Fin 7, ∑ j : Fin 7,
    if (i, j) ∈ S14 then (-1 : ℤ) else 0) = -4 by decide] at hcc
  have hd0 : d = 0 := by norm_num at hcc; linarith
  refine sub_eq_zero.mp (ext_basis7 (e := e) fun i ↦ ?_)
  change D (e i) = 0; rw [← e.sum_repr' (D (e i))]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  suffices h0 : ⟪D (e i), e j⟫_ℝ = 0 by rw [real_inner_comm, h0, zero_smul]
  by_cases hp : (i, j) ∈ S14
  · exact (mul_eq_zero.mp (by rw [(hS14 hp).1, hd0, neg_zero])).resolve_right (hS14 hp).2
  · exact hzero hp
private lemma g2Subalgebra_irr (T : Submodule ℝ (V →ₗ[ℝ] V)) (hTS : T ≤ g2SubalgebraEnd iso)
    (hTinv : ∀ g, ∀ A ∈ T, conjG2 iso g A ∈ T) : T = ⊥ ∨ T = g2SubalgebraEnd iso := by
  by_cases hTbot : T = ⊥; · exact Or.inl hTbot
  right; refine le_antisymm hTS fun C hC ↦ ?_
  obtain ⟨A, hAT, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTbot; have hAS := hTS hAT
  obtain ⟨v, hv⟩ : ∃ v : V, A v ≠ 0 := not_forall.mp fun h ↦ hA0 (LinearMap.ext h)
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h]); let u' := ‖v‖⁻¹ • v
  have hAu'0 : A u' ≠ 0 := by rw [map_smul]; exact smul_ne_zero (by simp [hv0]) hv
  let w' := ‖A u'‖⁻¹ • A u'
  have huw : ⟪u', w'⟫_ℝ = 0 := by
    have hs : ⟪u', A u'⟫_ℝ = 0 := by
      linarith [mem_skewEnd_iff.mp ((mem_g2SubalgebraEnd_iff iso).mp hAS).1 u' u',
        real_inner_comm (A u') u']
    rw [real_inner_smul_right, hs, mul_zero]
  have hAuw : ⟪A u', w'⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAu'0), one_mul]; exact norm_ne_zero_iff.mpr hAu'0
  let e := fanoBasis.map iso.symm; have he (k : Fin 7) : e k = iso.symm (fanoBasis k) := rfl
  obtain ⟨g, hgu, hgw⟩ := exists_g2V_pair iso
    ((unit_smul_norm hv0).trans (e.orthonormal.1 0).symm)
    ((unit_smul_norm hAu'0).trans (e.orthonormal.1 1).symm)
    (huw.trans (inner_fanoV iso (by decide)).symm)
  let A' := conjG2 iso g A; let B₁ := avgPow iso 4 autB A'; let B₂ := avgPow iso 2 autGam B₁
  have hB₁B := avgPow_fix iso (by norm_num) (eq_of_rlz (hBr.pow 4) rlz_one (by decide)) A'
  have hB₂B : conjG2 iso autB B₂ = B₂ := by
    simp only [B₂, avgPow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      conjG2_one, pow_one, conjG2_smul, conjG2_add]
    rw [hB₁B, ← conjG2_mul, eq_of_rlz (hBr.mul hGr) (hGr.mul (hBr.pow 3)) (by decide),
      conjG2_mul, conjG2_pow_fix iso hB₁B 3]
  have hB₂T : B₂ ∈ T :=
    avgPow_mem iso hTinv 2 autGam (avgPow_mem iso hTinv 4 autB (hTinv g A hAT))
  have hB₂01 : ⟪B₂ (e 0), e 1⟫_ℝ = ⟪A' (e 0), e 1⟫_ℝ := by
    rw [inner_avgPow iso (by norm_num)
        (by rw [neg_one_smul]; exact fanoV_neg iso hGr 0 0 rfl)
        (by rw [neg_one_smul]; exact fanoV_neg iso hGr 1 1 rfl) (by norm_num),
      inner_avgPow iso (by norm_num) (by rw [one_smul]; exact fanoV_pos iso hBr 0 0 rfl)
        (by rw [one_smul]; exact fanoV_pos iso hBr 1 1 rfl) (mul_one 1)]
  have hA'01 : ⟪B₂ (e 0), e 1⟫_ℝ ≠ 0 := by
    rw [hB₂01, conjG2_inner, (g2ActionV iso g).symm_apply_eq.mpr hgu.symm,
      (g2ActionV iso g).symm_apply_eq.mpr hgw.symm]; exact hAuw
  have hgen01T : g2Gen iso (e 0) (e 1) ∈ T := by
    have hB₂eq := g2Subalgebra_eq_smul_gen01 iso (hTS hB₂T) hB₂B
      (avgPow_fix iso (by norm_num) (eq_of_rlz (hGr.pow 2) rlz_one (by decide)) B₁)
    rw [← he 0, ← he 1] at hB₂eq
    have hnz : (3 / 2 : ℝ) * ⟪B₂ (e 0), e 1⟫_ℝ ≠ 0 := mul_ne_zero (by norm_num) hA'01
    exact (inv_smul_smul₀ hnz (g2Gen iso (e 0) (e 1))) ▸ T.smul_mem _ (hB₂eq ▸ hB₂T)
  rw [g2SubalgebraEnd_eq_sum_g2Gen iso hC]
  refine T.smul_mem _ (T.sum_mem fun i _ ↦ T.sum_mem fun j _ ↦ T.smul_mem _ ?_)
  by_cases hij : i = j
  · subst hij; have hz : g2Gen iso (e i) (e i) = 0 := by ext x; simp [g2Gen_apply]
    rw [← he i, hz]; exact T.zero_mem
  obtain ⟨γ, hγ0, hγ1⟩ := exists_g2V_pair iso ((norm_fanoV iso 0).trans (norm_fanoV iso i).symm)
    ((norm_fanoV iso 1).trans (norm_fanoV iso j).symm)
    ((inner_fanoV iso (by decide)).trans (inner_fanoV iso hij).symm)
  simp only [he] at hgen01T; have h := hTinv γ _ hgen01T
  rw [conjG2_g2Gen, hγ0, hγ1] at h; exact h
private lemma g2Subalgebra_schur (F : g2SubalgebraEnd iso →ₗ[ℝ] g2SubalgebraEnd iso)
    (hF : ∀ g (A : g2SubalgebraEnd iso),
      (F ⟨conjG2 iso g A.1, conjG2_mem_g2SubalgebraEnd iso g A.2⟩).1 = conjG2 iso g (F A).1) :
    ∃ c : ℝ, F = c • LinearMap.id := by
  let e0 := iso.symm (fanoBasis 0); let e1 := iso.symm (fanoBasis 1)
  let G0 : g2SubalgebraEnd iso := ⟨g2Gen iso e0 e1, g2Gen_mem iso e0 e1⟩
  have hfix (g : AlgAut) (hG0 : conjG2 iso g G0.1 = G0.1) : conjG2 iso g (F G0).1 = (F G0).1 := by
    rw [← hF g G0, show (⟨conjG2 iso g G0.1, conjG2_mem_g2SubalgebraEnd iso g G0.2⟩ :
      g2SubalgebraEnd iso) = G0 from Subtype.ext hG0]
  exact ⟨_, schur_of_irr_fixed iso (fun g _ ↦ conjG2_mem_g2SubalgebraEnd iso g)
    (g2Subalgebra_irr iso) F hF (g2Gen_fano01_ne_zero iso) (Subtype.ext
      (g2Subalgebra_eq_smul_gen01 iso (F G0).2
        (hfix autB (by simp only [G0, conjG2_g2Gen, e0, e1, fanoV_pos iso hBr 0 0 rfl,
          fanoV_pos iso hBr 1 1 rfl]))
        (hfix autGam (by simp only [G0, conjG2_g2Gen, e0, e1, fanoV_neg iso hGr 0 0 rfl,
          fanoV_neg iso hGr 1 1 rfl, g2Gen_neg_neg]))))⟩
end Private14

/-- The $14$-dimensional summand $\mathbf{14} \subset W$ is $G_2$-irreducible. -/
theorem g2Rep14_isIrreducible (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    IsG2Irreducible iso (g2Rep14 iso) := by
  rw [show g2Rep14 iso = Submodule.map (tensorOfEndLM iso) (g2SubalgebraEnd iso) by
    ext w; simp [mem_g2Rep14_iff iso, eq_comm]]
  exact irr_map_tensorOfEnd iso (g2SubalgebraEnd iso)
    (g2Gen_mem iso (iso.symm (fanoBasis 0)) (iso.symm (fanoBasis 1))) (g2Gen_fano01_ne_zero iso)
    (fun g _ h ↦ conjG2_mem_g2SubalgebraEnd iso g h) (g2Subalgebra_irr iso)

/-! ### Schur commutant algebra
$\mathrm{End}_{G_2}(W) \cong \mathbb{R} \oplus M_2(\mathbb{R}) \oplus \mathbb{R} \oplus
\mathbb{R}$ -/

/-- The subalgebra $\mathrm{End}_{G_2}(W) \subset \mathrm{End}_{\mathbb{R}}(W)$ of
$G_2$-equivariant endomorphisms of $W$. -/
def g2Commutant (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Subalgebra ℝ (octW V →ₗ[ℝ] octW V) where
  carrier := {T | IsG2Equivariant iso T}
  mul_mem' h₁ h₂ g := by
    change (_ ∘ₗ _) ∘ₗ _ = _ ∘ₗ (_ ∘ₗ _)
    rw [LinearMap.comp_assoc, h₂ g, ← LinearMap.comp_assoc, h₁ g, LinearMap.comp_assoc]
  one_mem' _ := by rw [Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  add_mem' h₁ h₂ g := by rw [LinearMap.add_comp, LinearMap.comp_add, h₁ g, h₂ g]
  zero_mem' _ := by simp
  algebraMap_mem' r _ := by
    rw [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]

theorem g2Commutant_mem_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {T : octW V →ₗ[ℝ] octW V} :
    T ∈ g2Commutant iso ↔ IsG2Equivariant iso T := Iff.rfl

section PrivateCommutant
variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
private def g2Part : Fin 5 → Submodule ℝ (octW V)
  | 0 => g2Rep1 iso | 1 => g2Rep7Real V | 2 => g2Rep7Imag iso | 3 => g2Rep14 iso
  | 4 => g2Rep27 iso
private def g2Proj : Fin 5 → (octW V →ₗ[ℝ] octW V)
  | 0 => (proj1Coeff iso).smulRight (tensorOfEnd iso LinearMap.id)
  | 1 => tensorOfRealLM V ∘ₗ realPart V
  | 2 => tensorOfEndLM iso ∘ₗ crossEndLM iso ∘ₗ proj7ImagVec iso
  | 3 => tensorOfEndLM iso ∘ₗ (g2SubalgebraEnd iso).subtype ∘ₗ proj14End iso
  | 4 => tensorOfEndLM iso ∘ₗ (symmTracelessEnd V).subtype ∘ₗ proj27End iso
private lemma g2Proj_mem (j : Fin 5) (w : octW V) : g2Proj iso j w ∈ g2Part iso j := by
  fin_cases j <;> simp only [g2Part, g2Proj, LinearMap.smulRight_apply, LinearMap.comp_apply,
    tensorOfRealLM_apply, tensorOfEndLM_apply, crossEndLM_apply, Submodule.subtype_apply]
  exacts [(mem_g2Rep1_iff iso).mpr ⟨_, rfl⟩, mem_g2Rep7Real_iff.mpr ⟨_, rfl⟩,
    (mem_g2Rep7Imag_iff iso).mpr ⟨_, rfl⟩,
    (mem_g2Rep14_iff iso).mpr ⟨_, (proj14End iso w).2, rfl⟩,
    (mem_g2Rep27_iff iso).mpr ⟨_, (proj27End iso w).2, rfl⟩]
private lemma sum_g2Proj (w : octW V) : ∑ j : Fin 5, g2Proj iso j w = w := by
  rw [Fin.sum_univ_five]; simp only [g2Proj, LinearMap.smulRight_apply, LinearMap.comp_apply,
    tensorOfRealLM_apply, tensorOfEndLM_apply, crossEndLM_apply, Submodule.subtype_apply]
  exact (eq_sum_g2Proj iso w).symm
private lemma g2Proj_diagAction (j : Fin 5) (g : AlgAut) (w : octW V) :
    g2Proj iso j (diagAction iso g w) = diagAction iso g (g2Proj iso j w) := by
  fin_cases j <;> simp only [g2Proj, LinearMap.smulRight_apply, LinearMap.comp_apply,
    tensorOfRealLM_apply, tensorOfEndLM_apply, crossEndLM_apply, Submodule.subtype_apply,
    proj1Coeff_diagAction, realPart_diagAction, proj7ImagVec_diagAction, proj14End_diagAction,
    proj27End_diagAction, map_smul, diagAction_tensorOfReal_eq, diagAction_tensorOfEnd_eq_conjG2,
    conjG2_id, conjG2_crossEnd]
private lemma proj_of_decomp (c : ℝ) (v u : V) {A₁₄ A₂₇ : V →ₗ[ℝ] V}
    (h₁₄ : A₁₄ ∈ g2SubalgebraEnd iso) (h₂₇ : A₂₇ ∈ symmTracelessEnd V) :
    let w := c • tensorOfEnd iso LinearMap.id + tensorOfReal v +
      tensorOfEnd iso (crossEnd iso u) + tensorOfEnd iso A₁₄ + tensorOfEnd iso A₂₇
    proj1Coeff iso w = c ∧ realPart V w = v ∧ proj7ImagVec iso w = u ∧
      (proj14End iso w).1 = A₁₄ ∧ (proj27End iso w).1 = A₂₇ := by
  intro w; obtain ⟨h₁₄sk, h₁₄cc⟩ := (mem_g2SubalgebraEnd_iff iso).mp h₁₄
  obtain ⟨h₂₇sy, h₂₇tr⟩ := mem_symmTracelessEnd_iff.mp h₂₇
  have hr : realPart V w = v := by simp only [w, map_add, map_smul, realPart_tensorOfReal,
    realPart_tensorOfEnd, smul_zero, zero_add, add_zero]
  have him : imagEndPart iso w = c • LinearMap.id + crossEnd iso u + A₁₄ + A₂₇ := by
    simp only [w, map_add, map_smul, imagEndPart_tensorOfReal, imagEndPart_tensorOfEnd, add_zero]
  have hc : proj1Coeff iso w = c := by
    rw [proj1Coeff_apply, him]; simp only [map_add, map_smul, trace_id_7 iso,
      trace_eq_zero_of_mem_skewEnd iso (mem_skewEnd_iff.mpr (inner_crossEnd_skew iso u)),
      trace_eq_zero_of_mem_skewEnd iso h₁₄sk, h₂₇tr, smul_eq_mul]; ring
  have hu : proj7ImagVec iso w = u := by
    rw [proj7ImagVec_apply, him]; simp only [map_add, map_smul, crossContract_id,
      crossContract_crossEnd, h₁₄cc, crossContract_of_isSymmetric iso h₂₇sy, smul_zero, zero_add,
      add_zero, smul_smul]; norm_num
  have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
  have hadj : LinearMap.adjoint (imagEndPart iso w) =
      c • LinearMap.id - crossEnd iso u - A₁₄ + A₂₇ := by
    rw [him]; simp only [map_add, map_smul, LinearMap.IsSymmetric.id.adjoint_eq,
      (mem_skewEnd_iff_adjoint iso).mp (mem_skewEnd_iff.mpr (inner_crossEnd_skew iso u)),
      (mem_skewEnd_iff_adjoint iso).mp h₁₄sk, h₂₇sy.adjoint_eq]
    ext x; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.neg_apply]; module
  have h14 : (proj14End iso w).1 = A₁₄ := by
    rw [coe_proj14End_apply, hu, hadj, him]; ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]; module
  have h27 : (proj27End iso w).1 = A₂₇ := by
    rw [coe_proj27End_apply, hc, hadj, him]; ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]; module
  exact ⟨hc, hr, hu, h14, h27⟩
private def blockOp (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) : octW V →ₗ[ℝ] octW V :=
  p.1 • g2Proj iso 0 +
  tensorOfRealLM V ∘ₗ (p.2.1 0 0 • realPart V + p.2.1 0 1 • proj7ImagVec iso) +
  tensorOfEndLM iso ∘ₗ crossEndLM iso ∘ₗ (p.2.1 1 0 • realPart V + p.2.1 1 1 • proj7ImagVec iso) +
  p.2.2.1 • g2Proj iso 3 + p.2.2.2 • g2Proj iso 4
private lemma blockOp_apply (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) (w : octW V) :
    blockOp iso p w = (p.1 * proj1Coeff iso w) • tensorOfEnd iso LinearMap.id +
      tensorOfReal (p.2.1 0 0 • realPart V w + p.2.1 0 1 • proj7ImagVec iso w) +
      tensorOfEnd iso (crossEnd iso (p.2.1 1 0 • realPart V w + p.2.1 1 1 • proj7ImagVec iso w)) +
      tensorOfEnd iso (p.2.2.1 • (proj14End iso w).1) +
      tensorOfEnd iso (p.2.2.2 • (proj27End iso w).1) := by
  simp only [blockOp, g2Proj, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, tensorOfRealLM_apply, tensorOfEndLM_apply, crossEndLM_apply,
    Submodule.subtype_apply, smul_smul, tensorOfEnd_smul]
private lemma blockOp_of_decomp (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) (c : ℝ) (v u : V)
    {A₁₄ A₂₇ : V →ₗ[ℝ] V} (h₁₄ : A₁₄ ∈ g2SubalgebraEnd iso) (h₂₇ : A₂₇ ∈ symmTracelessEnd V) :
    blockOp iso p (c • tensorOfEnd iso LinearMap.id + tensorOfReal v +
      tensorOfEnd iso (crossEnd iso u) + tensorOfEnd iso A₁₄ + tensorOfEnd iso A₂₇) =
    (p.1 * c) • tensorOfEnd iso LinearMap.id + tensorOfReal (p.2.1 0 0 • v + p.2.1 0 1 • u) +
      tensorOfEnd iso (crossEnd iso (p.2.1 1 0 • v + p.2.1 1 1 • u)) +
      tensorOfEnd iso (p.2.2.1 • A₁₄) + tensorOfEnd iso (p.2.2.2 • A₂₇) := by
  have h := proj_of_decomp iso c v u h₁₄ h₂₇
  rw [blockOp_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
private def blockAlgHom :
    (ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) →ₐ[ℝ] g2Commutant iso where
  toFun p := ⟨blockOp iso p, (isG2Equivariant_iff_forall_apply iso _).mpr fun g w ↦ by
    simp only [blockOp_apply, proj1Coeff_diagAction, realPart_diagAction, proj7ImagVec_diagAction,
      proj14End_diagAction, proj27End_diagAction, map_add, map_smul, diagAction_tensorOfReal_eq,
      diagAction_tensorOfEnd_eq_conjG2, conjG2_id, conjG2_smul, conjG2_crossEnd]⟩
  map_one' := Subtype.ext (LinearMap.ext fun w ↦ by
    simp only [blockOp_apply, Prod.fst_one, Prod.snd_one, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul, one_smul, zero_smul, add_zero, zero_add]
    exact (eq_sum_g2Proj iso w).symm)
  map_mul' p q := Subtype.ext (LinearMap.ext fun w ↦ by
    have hq := blockOp_of_decomp iso q (proj1Coeff iso w) (realPart V w) (proj7ImagVec iso w)
      (proj14End iso w).2 (proj27End iso w).2
    have hp := blockOp_of_decomp iso p (q.1 * proj1Coeff iso w)
      (q.2.1 0 0 • realPart V w + q.2.1 0 1 • proj7ImagVec iso w)
      (q.2.1 1 0 • realPart V w + q.2.1 1 1 • proj7ImagVec iso w)
      ((g2SubalgebraEnd iso).smul_mem q.2.2.1 (proj14End iso w).2)
      ((symmTracelessEnd V).smul_mem q.2.2.2 (proj27End iso w).2)
    have hpq := blockOp_of_decomp iso (p * q) (proj1Coeff iso w) (realPart V w)
      (proj7ImagVec iso w) (proj14End iso w).2 (proj27End iso w).2
    rw [← eq_sum_g2Proj iso w] at hq hpq
    change blockOp iso (p * q) w = blockOp iso p (blockOp iso q w); rw [hq, hp, hpq]
    simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, tensorOfReal_add, tensorOfReal_smul, crossEnd_add_left, crossEnd_smul_left,
      tensorOfEnd_add, tensorOfEnd_smul]; module)
  map_zero' := Subtype.ext (LinearMap.ext fun w ↦ by simp [blockOp_apply])
  map_add' p q := Subtype.ext (LinearMap.ext fun w ↦ by
    change blockOp iso (p + q) w = blockOp iso p w + blockOp iso q w
    simp only [blockOp_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_mul, add_smul,
      tensorOfReal_add, crossEnd_add_left, tensorOfEnd_add]; abel)
  commutes' r := Subtype.ext (LinearMap.ext fun w ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change blockOp iso (r • 1) w = r • w
    simp only [blockOp_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, zero_smul, add_zero, zero_add]
    conv_rhs => rw [eq_sum_g2Proj iso w]
    simp only [smul_add, smul_smul, tensorOfReal_smul, crossEnd_smul_left, tensorOfEnd_smul])
private lemma blockAlgHom_inj : Function.Injective (blockAlgHom iso) := fun p q hpq ↦ by
  let e0 := iso.symm (fanoBasis 0); let e1 := iso.symm (fanoBasis 1)
  have he0 : e0 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_fanoV]; norm_num)
  have hproj (c : ℝ) (v u : V) {A₁₄ A₂₇ : V →ₗ[ℝ] V} (h₁₄ : A₁₄ ∈ g2SubalgebraEnd iso)
      (h₂₇ : A₂₇ ∈ symmTracelessEnd V) :
      p.1 * c = q.1 * c ∧ p.2.1 0 0 • v + p.2.1 0 1 • u = q.2.1 0 0 • v + q.2.1 0 1 • u ∧
      p.2.1 1 0 • v + p.2.1 1 1 • u = q.2.1 1 0 • v + q.2.1 1 1 • u ∧
      p.2.2.1 • A₁₄ = q.2.2.1 • A₁₄ ∧ p.2.2.2 • A₂₇ = q.2.2.2 • A₂₇ := by
    have hw : blockOp iso p _ = blockOp iso q _ := LinearMap.congr_fun (congrArg Subtype.val hpq)
      (c • tensorOfEnd iso LinearMap.id + tensorOfReal v + tensorOfEnd iso (crossEnd iso u) +
        tensorOfEnd iso A₁₄ + tensorOfEnd iso A₂₇)
    rw [blockOp_of_decomp iso p c v u h₁₄ h₂₇, blockOp_of_decomp iso q c v u h₁₄ h₂₇] at hw
    have hp := proj_of_decomp iso (p.1 * c) (p.2.1 0 0 • v + p.2.1 0 1 • u)
      (p.2.1 1 0 • v + p.2.1 1 1 • u) ((g2SubalgebraEnd iso).smul_mem p.2.2.1 h₁₄)
      ((symmTracelessEnd V).smul_mem p.2.2.2 h₂₇)
    have hq := proj_of_decomp iso (q.1 * c) (q.2.1 0 0 • v + q.2.1 0 1 • u)
      (q.2.1 1 0 • v + q.2.1 1 1 • u) ((g2SubalgebraEnd iso).smul_mem q.2.2.1 h₁₄)
      ((symmTracelessEnd V).smul_mem q.2.2.2 h₂₇)
    exact ⟨by rw [← hp.1, hw, hq.1], by rw [← hp.2.1, hw, hq.2.1],
      by rw [← hp.2.2.1, hw, hq.2.2.1], by rw [← hp.2.2.2.1, hw, hq.2.2.2.1],
      by rw [← hp.2.2.2.2, hw, hq.2.2.2.2]⟩
  have hA := hproj 1 e0 0 (g2Gen_mem iso e0 e1) (symmRankOne_mem iso (norm_fanoV iso 0))
  have hB := hproj 0 0 e0 (g2SubalgebraEnd iso).zero_mem (symmTracelessEnd V).zero_mem
  simp only [mul_one, smul_zero, add_zero, zero_add] at hA hB
  refine Prod.ext hA.1 (Prod.ext (Matrix.ext fun i j ↦ ?_) (Prod.ext
    (smul_left_injective ℝ (g2Gen_fano01_ne_zero iso) hA.2.2.2.1)
    (smul_left_injective ℝ (symmRankOne_fano0_ne_zero iso) hA.2.2.2.2)))
  fin_cases i <;> fin_cases j <;> exact smul_left_injective ℝ he0 (by
    first | exact hA.2.1 | exact hB.2.1 | exact hA.2.2.1 | exact hB.2.2.1)
private lemma eq_zero_intertwiner {S₁ S₂ : Submodule ℝ (octW V)}
    (h1 : IsG2Irreducible iso S₁) (h2 : IsG2Irreducible iso S₂)
    (hfin : Module.finrank ℝ S₁ ≠ Module.finrank ℝ S₂) (L : octW V →ₗ[ℝ] octW V)
    (hmap : ∀ w ∈ S₁, L w ∈ S₂) (heq : ∀ g w, L (diagAction iso g w) = diagAction iso g (L w))
    {w : octW V} (hw : w ∈ S₁) : L w = 0 := by
  have hm₁ (g x) (hx : x ∈ S₁) : diagAction iso g x ∈ S₁ :=
    (Set.ext_iff.mp (h1.2.1 g) (diagAction iso g x)).mp ⟨x, hx, rfl⟩
  have hK := h1.2.2 (S₁ ⊓ LinearMap.ker L) inf_le_left fun g x ⟨hx1, hxk⟩ ↦
    ⟨hm₁ g x hx1, by simp [LinearMap.mem_ker, heq, LinearMap.mem_ker.mp hxk]⟩
  have hR := h2.2.2 (Submodule.map L S₁) (Submodule.map_le_iff_le_comap.mpr hmap) <| by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨diagAction iso g x, hm₁ g x hx, heq g x⟩
  by_contra hne
  have hKne : S₁ ⊓ LinearMap.ker L ≠ S₁ := fun ht ↦ hne (LinearMap.mem_ker.mp (ht ▸ hw).2)
  have hRne : Submodule.map L S₁ ≠ ⊥ :=
    fun hb ↦ hne ((Submodule.mem_bot ℝ).mp (hb ▸ Submodule.mem_map_of_mem hw))
  let L' : S₁ →ₗ[ℝ] S₂ := (L.domRestrict S₁).codRestrict S₂ fun x ↦ hmap x.1 x.2
  exact hfin (LinearEquiv.ofBijective L' ⟨fun x y hxy ↦ Subtype.ext <| sub_eq_zero.mp <|
      (Submodule.mem_bot ℝ).mp <| (hK.resolve_right hKne) ▸ Submodule.mem_inf.mpr
        ⟨S₁.sub_mem x.2 y.2, LinearMap.mem_ker.mpr <| by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy⟩,
    fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := ((hR.resolve_left hRne).symm ▸ y.2 : y.1 ∈ Submodule.map L S₁)
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).finrank_eq
private lemma blockAlgHom_surj : Function.Surjective (blockAlgHom iso) := by
  rintro ⟨T, hT⟩
  have hTw (g : AlgAut) (w : octW V) := (isG2Equivariant_iff_forall_apply iso T).mp hT g w
  have hirr (i : Fin 5) : IsG2Irreducible iso (g2Part iso i) := by
    fin_cases i; exacts [g2Rep1_isIrreducible iso, g2Rep7Real_isIrreducible iso,
      g2Rep7Imag_isIrreducible iso, g2Rep14_isIrreducible iso, g2Rep27_isIrreducible iso]
  have hfin (i : Fin 5) : Module.finrank ℝ (g2Part iso i) = ![1, 7, 7, 14, 27] i := by
    fin_cases i; exacts [finrank_g2Rep1 iso, finrank_g2Rep7Real iso, finrank_g2Rep7Imag iso,
      finrank_g2Rep14 iso, finrank_g2Rep27 iso]
  have hzero (i j : Fin 5) (h : ![1, 7, 7, 14, 27] i ≠ ![1, 7, 7, 14, 27] j) {w : octW V}
      (hw : w ∈ g2Part iso i) : g2Proj iso j (T w) = 0 :=
    eq_zero_intertwiner iso (hirr i) (hirr j) (by simpa only [hfin] using h) (g2Proj iso j ∘ₗ T)
      (fun x _ ↦ g2Proj_mem iso j _)
      (fun g x ↦ by simp only [LinearMap.comp_apply, hTw, g2Proj_diagAction]) hw
  have huniq {i : Fin 5} (hi : ∀ j, ![1, 7, 7, 14, 27] j = ![1, 7, 7, 14, 27] i → j = i)
      {w : octW V} (hw : w ∈ g2Part iso i) : T w = g2Proj iso i (T w) := by
    conv_lhs => rw [← sum_g2Proj iso (T w), Finset.sum_eq_single i (fun j _ hji ↦
      hzero i j (fun h ↦ hji (hi j h.symm)) hw) (fun h ↦ absurd (Finset.mem_univ i) h)]
  let a₁ : ℝ := proj1Coeff iso (T (tensorOfEnd iso LinearMap.id))
  have hTw₀ : T (tensorOfEnd iso LinearMap.id) = a₁ • tensorOfEnd iso LinearMap.id :=
    huniq (i := 0) (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
      ((mem_g2Rep1_iff iso).mpr ⟨1, (one_smul ℝ _).symm⟩)
  let φ₇ : V →ₗ[ℝ] octW V := tensorOfEndLM iso ∘ₗ crossEndLM iso
  have hφ₇ (g : AlgAut) (u : V) : φ₇ (g2ActionV iso g u) = diagAction iso g (φ₇ u) := by
    simp only [φ₇, LinearMap.comp_apply, tensorOfEndLM_apply, crossEndLM_apply,
      diagAction_tensorOfEnd_eq_conjG2, conjG2_crossEnd]
  have schur7 (f : V →ₗ[ℝ] octW V) (p : octW V →ₗ[ℝ] V)
      (hf : ∀ g v, f (g2ActionV iso g v) = diagAction iso g (f v))
      (hp : ∀ g w, p (diagAction iso g w) = g2ActionV iso g (p w)) :
      ∃ c : ℝ, p ∘ₗ T ∘ₗ f = c • LinearMap.id :=
    g2ActionV_schur iso fun g v ↦ by simp only [LinearMap.comp_apply]; rw [hf, hTw, hp]
  obtain ⟨m₀₀, hm₀₀⟩ := schur7 (tensorOfRealLM V) (realPart V) (fun _ _ ↦ by simp)
    (realPart_diagAction iso)
  obtain ⟨m₀₁, hm₀₁⟩ := schur7 φ₇ (realPart V) hφ₇ (realPart_diagAction iso)
  obtain ⟨m₁₀, hm₁₀⟩ := schur7 (tensorOfRealLM V) (proj7ImagVec iso) (fun _ _ ↦ by simp)
    (proj7ImagVec_diagAction iso)
  obtain ⟨m₁₁, hm₁₁⟩ := schur7 φ₇ (proj7ImagVec iso) hφ₇ (proj7ImagVec_diagAction iso)
  have h7 (i : Fin 5) (hi : ![1, 7, 7, 14, 27] i = 7) {w : octW V} (hw : w ∈ g2Part iso i)
      {a b : ℝ} {x : V} (ha : realPart V (T w) = a • x) (hb : proj7ImagVec iso (T w) = b • x) :
      T w = a • tensorOfReal x + b • tensorOfEnd iso (crossEnd iso x) := by
    conv_lhs => rw [← sum_g2Proj iso (T w), Fin.sum_univ_five]
    rw [hzero i 0 (by rw [hi]; decide) hw, hzero i 3 (by rw [hi]; decide) hw,
      hzero i 4 (by rw [hi]; decide) hw, zero_add, add_zero, add_zero]
    simp only [g2Proj, LinearMap.comp_apply, tensorOfRealLM_apply, tensorOfEndLM_apply,
      crossEndLM_apply, ha, hb, tensorOfReal_smul, crossEnd_smul_left, tensorOfEnd_smul]
  obtain ⟨a₁₄, ha₁₄⟩ := g2Subalgebra_schur iso
    (proj14End iso ∘ₗ T ∘ₗ tensorOfEndLM iso ∘ₗ (g2SubalgebraEnd iso).subtype) fun g A ↦ by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, tensorOfEndLM_apply,
      ← diagAction_tensorOfEnd_eq_conjG2, hTw, proj14End_diagAction]
  obtain ⟨a₂₇, ha₂₇⟩ := symmTraceless_schur iso
    (proj27End iso ∘ₗ T ∘ₗ tensorOfEndLM iso ∘ₗ (symmTracelessEnd V).subtype) fun g A ↦ by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, tensorOfEndLM_apply,
      ← diagAction_tensorOfEnd_eq_conjG2, hTw, proj27End_diagAction]
  have h14 {A : V →ₗ[ℝ] V} (hA : A ∈ g2SubalgebraEnd iso) :
      T (tensorOfEnd iso A) = a₁₄ • tensorOfEnd iso A := by
    rw [huniq (i := 3) (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
      ((mem_g2Rep14_iff iso).mpr ⟨A, hA, rfl⟩)]
    simpa [g2Proj, tensorOfEnd_smul] using congrArg (fun X : g2SubalgebraEnd iso ↦
      tensorOfEnd iso X.1) (LinearMap.congr_fun ha₁₄ ⟨A, hA⟩)
  have h27 {A : V →ₗ[ℝ] V} (hA : A ∈ symmTracelessEnd V) :
      T (tensorOfEnd iso A) = a₂₇ • tensorOfEnd iso A := by
    rw [huniq (i := 4) (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
      ((mem_g2Rep27_iff iso).mpr ⟨A, hA, rfl⟩)]
    simpa [g2Proj, tensorOfEnd_smul] using congrArg (fun X : symmTracelessEnd V ↦
      tensorOfEnd iso X.1) (LinearMap.congr_fun ha₂₇ ⟨A, hA⟩)
  let p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ := (a₁, !![m₀₀, m₀₁; m₁₀, m₁₁], a₁₄, a₂₇)
  refine ⟨p, Subtype.ext (LinearMap.ext fun w ↦ ?_)⟩
  have hbo := blockOp_of_decomp iso p (proj1Coeff iso w) (realPart V w) (proj7ImagVec iso w)
    (proj14End iso w).2 (proj27End iso w).2
  rw [← eq_sum_g2Proj iso w] at hbo
  change blockOp iso p w = T w; rw [hbo]; conv_rhs => rw [eq_sum_g2Proj iso w]
  simp only [map_add, map_smul, hTw₀,
    h7 1 rfl (mem_g2Rep7Real_iff.mpr ⟨realPart V w, rfl⟩)
      (by simpa [tensorOfRealLM_apply] using LinearMap.congr_fun hm₀₀ (realPart V w))
      (by simpa [tensorOfRealLM_apply] using LinearMap.congr_fun hm₁₀ (realPart V w)),
    h7 2 rfl ((mem_g2Rep7Imag_iff iso).mpr ⟨proj7ImagVec iso w, rfl⟩)
      (by simpa [φ₇] using LinearMap.congr_fun hm₀₁ (proj7ImagVec iso w))
      (by simpa [φ₇] using LinearMap.congr_fun hm₁₁ (proj7ImagVec iso w)),
    h14 (proj14End iso w).2, h27 (proj27End iso w).2, tensorOfReal_smul, tensorOfReal_add,
    crossEnd_smul_left, crossEnd_add_left, tensorOfEnd_smul, tensorOfEnd_add]
  dsimp only [p]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one]; module
end PrivateCommutant

/-- Explicit $\mathbb{R}$-algebra isomorphism
$\mathrm{End}_{G_2}(W) \cong \mathbb{R} \oplus M_2(\mathbb{R}) \oplus \mathbb{R} \oplus
\mathbb{R}$. -/
def g2CommutantEquiv (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2Commutant iso ≃ₐ[ℝ] ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ :=
  (AlgEquiv.ofBijective (blockAlgHom iso) ⟨blockAlgHom_inj iso, blockAlgHom_surj iso⟩).symm

@[simp] theorem coe_g2CommutantEquiv_symm_apply_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) {w : octW V} (hw : w ∈ g2Rep1 iso) :
    ((g2CommutantEquiv iso).symm p).1 w = p.1 • w := by
  obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp hw; change blockOp iso p _ = _
  simpa [smul_smul] using blockOp_of_decomp iso p c 0 0
    (g2SubalgebraEnd iso).zero_mem (symmTracelessEnd V).zero_mem

@[simp] theorem coe_g2CommutantEquiv_symm_apply_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) (v : V) :
    ((g2CommutantEquiv iso).symm p).1 (tensorOfReal v) =
      p.2.1 0 0 • tensorOfReal v + p.2.1 1 0 • tensorOfEnd iso (crossEnd iso v) := by
  change blockOp iso p _ = _; simpa [crossEnd_smul_left] using
    blockOp_of_decomp iso p 0 v 0 (g2SubalgebraEnd iso).zero_mem (symmTracelessEnd V).zero_mem

@[simp] theorem coe_g2CommutantEquiv_symm_apply_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) (u : V) :
    ((g2CommutantEquiv iso).symm p).1 (tensorOfEnd iso (crossEnd iso u)) =
      p.2.1 0 1 • tensorOfReal u + p.2.1 1 1 • tensorOfEnd iso (crossEnd iso u) := by
  change blockOp iso p _ = _; simpa [crossEnd_smul_left] using
    blockOp_of_decomp iso p 0 0 u (g2SubalgebraEnd iso).zero_mem (symmTracelessEnd V).zero_mem

theorem coe_g2CommutantEquiv_symm_apply_g2Rep7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) (v u : V) :
    ((g2CommutantEquiv iso).symm p).1 (tensorOfReal v + tensorOfEnd iso (crossEnd iso u)) =
      tensorOfReal (p.2.1 0 0 • v + p.2.1 0 1 • u) +
        tensorOfEnd iso (crossEnd iso (p.2.1 1 0 • v + p.2.1 1 1 • u)) := by
  simp only [map_add, coe_g2CommutantEquiv_symm_apply_tensorOfReal,
    coe_g2CommutantEquiv_symm_apply_crossEnd, tensorOfReal_add, tensorOfReal_smul,
    crossEnd_add_left, crossEnd_smul_left, tensorOfEnd_add, tensorOfEnd_smul]; abel

@[simp] theorem coe_g2CommutantEquiv_symm_apply_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) {w : octW V} (hw : w ∈ g2Rep14 iso) :
    ((g2CommutantEquiv iso).symm p).1 w = p.2.2.1 • w := by
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp hw; change blockOp iso p _ = _
  simpa using blockOp_of_decomp iso p 0 0 0 hA (symmTracelessEnd V).zero_mem

@[simp] theorem coe_g2CommutantEquiv_symm_apply_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (p : ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) {w : octW V} (hw : w ∈ g2Rep27 iso) :
    ((g2CommutantEquiv iso).symm p).1 w = p.2.2.2 • w := by
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep27_iff iso).mp hw; change blockOp iso p _ = _
  simpa using blockOp_of_decomp iso p 0 0 0 (g2SubalgebraEnd iso).zero_mem hA

theorem g2CommutantEquiv_apply_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    {w : octW V} (hw : w ∈ g2Rep1 iso) : T.1 w = (g2CommutantEquiv iso T).1 • w := by
  simpa using coe_g2CommutantEquiv_symm_apply_g2Rep1 iso (g2CommutantEquiv iso T) hw

theorem g2CommutantEquiv_apply_tensorOfReal (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    (v : V) : T.1 (tensorOfReal v) = (g2CommutantEquiv iso T).2.1 0 0 • tensorOfReal v +
      (g2CommutantEquiv iso T).2.1 1 0 • tensorOfEnd iso (crossEnd iso v) := by
  simpa using coe_g2CommutantEquiv_symm_apply_tensorOfReal iso (g2CommutantEquiv iso T) v

theorem g2CommutantEquiv_apply_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    (u : V) : T.1 (tensorOfEnd iso (crossEnd iso u)) =
      (g2CommutantEquiv iso T).2.1 0 1 • tensorOfReal u +
      (g2CommutantEquiv iso T).2.1 1 1 • tensorOfEnd iso (crossEnd iso u) := by
  simpa using coe_g2CommutantEquiv_symm_apply_crossEnd iso (g2CommutantEquiv iso T) u

theorem g2CommutantEquiv_apply_g2Rep7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    (v u : V) : T.1 (tensorOfReal v + tensorOfEnd iso (crossEnd iso u)) =
      tensorOfReal ((g2CommutantEquiv iso T).2.1 0 0 • v + (g2CommutantEquiv iso T).2.1 0 1 • u) +
        tensorOfEnd iso (crossEnd iso
          ((g2CommutantEquiv iso T).2.1 1 0 • v + (g2CommutantEquiv iso T).2.1 1 1 • u)) := by
  simpa using coe_g2CommutantEquiv_symm_apply_g2Rep7 iso (g2CommutantEquiv iso T) v u

theorem g2CommutantEquiv_apply_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    {w : octW V} (hw : w ∈ g2Rep14 iso) : T.1 w = (g2CommutantEquiv iso T).2.2.1 • w := by
  simpa using coe_g2CommutantEquiv_symm_apply_g2Rep14 iso (g2CommutantEquiv iso T) hw

theorem g2CommutantEquiv_apply_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (T : g2Commutant iso)
    {w : octW V} (hw : w ∈ g2Rep27 iso) : T.1 w = (g2CommutantEquiv iso T).2.2.2 • w := by
  simpa using coe_g2CommutantEquiv_symm_apply_g2Rep27 iso (g2CommutantEquiv iso T) hw

/-- Schur block form for any $G_2$-equivariant endomorphism $T \in \mathrm{End}_{G_2}(W)$: $T$
acts by scalars $a_1, a_{14}, a_{27}$ on $\mathbf{1}, \mathbf{14}, \mathbf{27}$ and by a
$2 \times 2$ real matrix $M$ mixing $\mathbf{7}_{\mathrm{re}}$ and $\mathbf{7}_{\mathrm{im}}$. -/
theorem g2Commutant_block_form (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {T : octW V →ₗ[ℝ] octW V}
    (hT : T ∈ g2Commutant iso) :
    ∃ a₁ a₁₄ a₂₇ : ℝ, ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ w ∈ g2Rep1 iso, T w = a₁ • w) ∧
      (∀ v u : V, T (tensorOfReal v + tensorOfEnd iso (crossEnd iso u)) =
        tensorOfReal (M 0 0 • v + M 0 1 • u) +
          tensorOfEnd iso (crossEnd iso (M 1 0 • v + M 1 1 • u))) ∧
      (∀ w ∈ g2Rep14 iso, T w = a₁₄ • w) ∧ (∀ w ∈ g2Rep27 iso, T w = a₂₇ • w) :=
  let p := g2CommutantEquiv iso ⟨T, hT⟩
  ⟨p.1, p.2.2.1, p.2.2.2, p.2.1, fun _ hw ↦ g2CommutantEquiv_apply_g2Rep1 iso ⟨T, hT⟩ hw,
    fun v u ↦ g2CommutantEquiv_apply_g2Rep7 iso ⟨T, hT⟩ v u,
    fun _ hw ↦ g2CommutantEquiv_apply_g2Rep14 iso ⟨T, hT⟩ hw,
    fun _ hw ↦ g2CommutantEquiv_apply_g2Rep27 iso ⟨T, hT⟩ hw⟩

/-- The Schur commutant $\mathrm{End}_{G_2}(W)$ has real dimension $1 + 4 + 1 + 1 = 7$. -/
theorem finrank_g2Commutant (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (g2Commutant iso) = 7 := by
  let e7 : (ℝ × Matrix (Fin 2) (Fin 2) ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2.1 0 0, p.2.1 0 1, p.2.1 1 0, p.2.1 1 1, p.2.2.1, p.2.2.2]
      invFun := fun f ↦ (f 0, !![f 1, f 2; f 3, f 4], f 5, f 6)
      left_inv := fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> rfl) (Prod.ext rfl rfl))
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  rw [((g2CommutantEquiv iso).toLinearEquiv.trans e7).finrank_eq, Module.finrank_fin_fun]

end G2Irreducibility
end
end Papers.arxiv_2606_08299
end
