module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.ParityPolytope

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-!
# Regular Lower-Hull Triangulation of the Even Parity Polytope

This module constructs the regular lower-hull triangulation `evenSortRegularTriangulation n`
of the even parity polytope $P_n^{\mathrm{even}}$ induced by the subset weight function $H$ and
establishes space coverage (`evenSortRegularTriangulation_space_eq`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11512.evenSortRegularTriangulation`,
  `Papers.arxiv_2609_11512.mem_faces_evenSortRegularTriangulation_iff`,
  `Papers.arxiv_2609_11512.isRegular_evenSortRegularTriangulation`,
  `Papers.arxiv_2609_11512.pairwiseEvenSorted_of_mem_evenSortRegularTriangulation`.
* `Papers.arxiv_2609_11512.exists_supporting_functional_of_isMinOn`: supporting hyperplane
  extraction for weight-minimizing convex combinations on $P_n^{\mathrm{even}}$.
* `Papers.arxiv_2609_11512.evenSortRegularTriangulation_space_eq`:
  `(evenSortRegularTriangulation n).space = evenParityPolytope n`.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`cor:triangulation`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11512

open MvPolynomial

/-! ### 1. Regular Triangulation Construction and Basic API -/

/-- The regular triangulation `evenSortRegularTriangulation n` of `evenParityPolytope n` induced
by the subset weight function $H$. -/
noncomputable def evenSortRegularTriangulation (n : ℕ) :
    Geometry.SimplicialComplex ℝ (Fin n → ℝ) :=
  Geometry.SimplicialComplex.ofErase
    { s : Finset (Fin n → ℝ) | IsRegularLowerFace n s }
    (fun s hs ↦ by
      classical
      have haff := affineIndependent_evenParityVertex_of_pairwiseEvenSorted
        (pairwiseEvenSorted_of_isRegularLowerFace hs)
      have hex_pre : ∀ y ∈ evenParityVertexSet n,
          ∃ A : EvenSubset n, evenParityVertex n A = y := fun _ hy ↦ by
        rwa [evenParityVertexSet_def] at hy
      let pre (y : Fin n → ℝ) : EvenSubset n :=
        if hy : y ∈ evenParityVertexSet n then (hex_pre y hy).choose else ⟨∅, Even.zero⟩
      have hpre_eq : ∀ {y : Fin n → ℝ} (hy : y ∈ evenParityVertexSet n),
          evenParityVertex n (pre y) = y := fun {y} hy ↦ by
        dsimp only [pre]
        rw [dite_eq_left hy]
        exact (hex_pre y hy).choose_spec
      let e : s ≃ { A : EvenSubset n | evenParityVertex n A ∈ s } :=
        { toFun := fun v ↦
            ⟨pre v.1, by
              have hv : v.1 ∈ evenParityVertexSet n := hs.subset v.2
              have hval := hpre_eq hv
              change evenParityVertex n (pre v.1) ∈ s
              rw [hval]; exact v.2⟩
          invFun := fun A ↦ ⟨evenParityVertex n A.1, A.2⟩
          left_inv := fun v ↦ by
            apply Subtype.ext
            exact hpre_eq (hs.subset v.2)
          right_inv := fun A ↦ by
            apply Subtype.ext; apply evenParityVertex_injective n
            exact hpre_eq (by rw [evenParityVertexSet_def]; exact ⟨A.1, rfl⟩) }
      have hcomp : ((↑) : s → Fin n → ℝ) =
          (fun A : { A : EvenSubset n | evenParityVertex n A ∈ s } ↦
            evenParityVertex n A.1) ∘ e := by
        ext v i
        exact congrFun (hpre_eq (hs.subset v.2)).symm i
      rw [hcomp]
      exact haff.comp_embedding e.toEmbedding)
    (down_closed_isRegularLowerFace n)
    (fun _ hs _ ht ↦ by
      rw [← Finset.coe_inter]
      exact inter_subset_convexHull_of_isRegularLowerFace hs ht)

/-- Characterization of faces of `evenSortRegularTriangulation n`. -/
theorem mem_faces_evenSortRegularTriangulation_iff (n : ℕ) {s : Finset (Fin n → ℝ)} :
    s ∈ (evenSortRegularTriangulation n).faces ↔ IsRegularLowerFace n s ∧ s.Nonempty := by
  rw [evenSortRegularTriangulation, Geometry.SimplicialComplex.ofErase_faces, Set.mem_sdiff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.nonempty_iff_ne_empty]

/-- Every face of `evenSortRegularTriangulation n` is a regular lower-hull face of $H$. -/
theorem isRegular_evenSortRegularTriangulation (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs : s ∈ (evenSortRegularTriangulation n).faces) :
    IsRegularLowerFace n s :=
  (mem_faces_evenSortRegularTriangulation_iff n).mp hs |>.1

/-- Every face of `evenSortRegularTriangulation n` has pairwise even-sorted vertices. -/
theorem pairwiseEvenSorted_of_mem_evenSortRegularTriangulation (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs : s ∈ (evenSortRegularTriangulation n).faces) :
    IsPairwiseEvenSortedSubset { A : EvenSubset n | evenParityVertex n A ∈ s } :=
  pairwiseEvenSorted_of_isRegularLowerFace (isRegular_evenSortRegularTriangulation n hs)

/-! ### 2. Supporting Hyperplane Extraction and Space Coverage -/

/-- Any weight vector `w₀` on `EvenSubset n` minimizing the $H$-weight among convex
combinations representing `x : Fin n → ℝ` admits a supporting affine functional $y \mapsto
\psi(y) + c \le H(A)$ that is tight on the support of `w₀`. -/
theorem exists_supporting_functional_of_isMinOn {n : ℕ} (x : Fin n → ℝ)
    (w₀ : EvenSubset n → ℝ)
    (hw₀_nonneg : ∀ A : EvenSubset n, 0 ≤ w₀ A)
    (hw₀_sum : ∑ A : EvenSubset n, w₀ A = 1)
    (hw₀_eval : ∑ A : EvenSubset n, w₀ A • evenParityVertex n A = x)
    (hw₀_min : ∀ w : EvenSubset n → ℝ,
      (∀ A : EvenSubset n, 0 ≤ w A) →
      ∑ A : EvenSubset n, w A = 1 →
      ∑ A : EvenSubset n, w A • evenParityVertex n A = x →
      ∑ A : EvenSubset n, w₀ A * (subsetWeightH n A : ℝ) ≤
        ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ)) :
    ∃ (ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ A : EvenSubset n, ψ (evenParityVertex n A) + c ≤ (subsetWeightH n A : ℝ)) ∧
      (∀ A : EvenSubset n, w₀ A ≠ 0 →
        ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)) := by
  classical
  let Δ : Set (EvenSubset n → ℝ) :=
    { w | (∀ A : EvenSubset n, 0 ≤ w A) ∧ ∑ A : EvenSubset n, w A = 1 }
  have hΔ_comp : IsCompact Δ := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : EvenSubset n ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have heq : Δ = (Set.pi Set.univ fun _ : EvenSubset n ↦ Set.Icc (0 : ℝ) 1) ∩
        { w : EvenSubset n → ℝ | ∑ A : EvenSubset n, w A = 1 } := by
      ext w
      simp only [Δ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
      refine ⟨fun ⟨h0, hsum⟩ ↦ ⟨fun A ↦ ⟨h0 A, ?_⟩, hsum⟩, fun ⟨h01, hsum⟩ ↦
        ⟨fun A ↦ (h01 A).1, hsum⟩⟩
      calc w A ≤ ∑ B : EvenSubset n, w B :=
            Finset.single_le_sum (fun B _ ↦ h0 B) (Finset.mem_univ A)
        _ = 1 := hsum
    rw [heq]
    refine hcube.inter_right (isClosed_eq ?_ continuous_const)
    have hcont_sum : ∀ s : Finset (EvenSubset n),
        Continuous fun w : EvenSubset n → ℝ ↦ ∑ A ∈ s, w A := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    exact hcont_sum Finset.univ
  let evalX : (EvenSubset n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w ↦ ∑ A : EvenSubset n, w A • evenParityVertex n A
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [smul_smul, Finset.smul_sum] }
  let evalH : (EvenSubset n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ)
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hevalH_cont : Continuous evalH := by
    have hcont : ∀ s : Finset (EvenSubset n),
        Continuous fun w : EvenSubset n → ℝ ↦ ∑ A ∈ s, w A * (subsetWeightH n A : ℝ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).mul continuous_const).add ih
    exact hcont Finset.univ
  let Δ_S (S : Finset (EvenSubset n)) : Set (EvenSubset n → ℝ) :=
    { w | (∀ A : EvenSubset n, 0 ≤ w A) ∧ (∀ A ∉ S, w A = 0) ∧ ∑ A ∈ S, w A = 1 }
  have hΔ_S_conv : ∀ S : Finset (EvenSubset n), Convex ℝ (Δ_S S) := by
    intro S u hu v hv a b ha hb hab
    refine ⟨fun A ↦ add_nonneg (mul_nonneg ha (hu.1 A)) (mul_nonneg hb (hv.1 A)),
      fun A hA ↦ by simp [hu.2.1 A hA, hv.2.1 A hA], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2.2, hv.2.2, mul_one]
    exact hab
  have hΔ_S_comp : ∀ S : Finset (EvenSubset n), IsCompact (Δ_S S) := by
    intro S
    have heq : Δ_S S = Δ ∩ { w : EvenSubset n → ℝ | ∀ A ∉ S, w A = 0 } := by
      ext w
      simp only [Δ_S, Δ, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun ⟨h0, hsupp, hsum⟩ ↦ ⟨⟨h0, ?_⟩, hsupp⟩, fun ⟨⟨h0, hsum⟩, hsupp⟩ ↦
        ⟨h0, hsupp, ?_⟩⟩
      · rw [← Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ hsupp A hA]; exact hsum
      · rw [Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ hsupp A hA]; exact hsum
    rw [heq]
    have hclosed : IsClosed { w : EvenSubset n → ℝ | ∀ A ∉ S, w A = 0 } := by
      have heq2 : { w : EvenSubset n → ℝ | ∀ A ∉ S, w A = 0 } =
          ⋂ A ∈ Finset.univ \ S, { w : EvenSubset n → ℝ | w A = 0 } := by
        ext w; simp
      rw [heq2]
      exact isClosed_biInter fun A _ ↦ isClosed_eq (continuous_apply A) continuous_const
    exact hΔ_comp.inter_right hclosed
  have hsupp_ind : ∀ (k : ℕ) (S : Finset (EvenSubset n)), S.card = k → S.Nonempty →
      ∀ (w : EvenSubset n → ℝ), w ∈ Δ_S S → evalX w = x →
        (∀ w' ∈ Δ_S S, evalX w' = x → evalH w ≤ evalH w') →
        ∃ (ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
          (∀ A ∈ S, ψ (evenParityVertex n A) + c ≤ (subsetWeightH n A : ℝ)) ∧
          (∀ A ∈ S, w A ≠ 0 → ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard hSne w hwΔ hwx hw_min
      by_cases hcard1 : S.card = 1
      · obtain ⟨A₀, rfl⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨0, (subsetWeightH n A₀ : ℝ), fun A hA ↦ ?_, fun A hA _ ↦ ?_⟩
        · rw [Finset.mem_singleton.mp hA]; simp
        · rw [Finset.mem_singleton.mp hA]; simp
      · let V_S : Submodule ℝ (Fin n → ℝ) :=
          Submodule.span ℝ ((fun A : EvenSubset n ↦ evenParityVertex n A - x) '' (S : Set _))
        have hmem_VS : ∀ A ∈ S, evenParityVertex n A - x ∈ V_S := fun A hA ↦
          Submodule.subset_span ⟨A, Finset.mem_coe.mpr hA, rfl⟩
        let liftVS : (EvenSubset n → ℝ) →ₗ[ℝ] (V_S × ℝ) :=
          { toFun := fun u ↦
              (∑ A ∈ S.attach, u A.1 • ⟨evenParityVertex n A.1 - x, hmem_VS A.1 A.2⟩,
                evalH u)
            map_add' := fun u₁ u₂ ↦ Prod.ext
              (by apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib])
              (map_add evalH u₁ u₂)
            map_smul' := fun r u ↦ Prod.ext
              (by simp [smul_smul, Finset.smul_sum])
              (map_smul evalH r u) }
        have hliftVS_cont : Continuous liftVS := by
          refine Continuous.prodMk ?_ hevalH_cont
          have hcont : ∀ s : Finset { A : EvenSubset n // A ∈ S },
              Continuous fun u : EvenSubset n → ℝ ↦
                ∑ A ∈ s, u A.1 • (⟨evenParityVertex n A.1 - x, hmem_VS A.1 A.2⟩ : V_S) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ihs =>
              simp only [Finset.sum_insert ha]
              exact ((continuous_apply a.1).smul continuous_const).add ihs
          exact hcont S.attach
        let Q_S : Set (V_S × ℝ) := liftVS '' Δ_S S
        have hQS_conv : Convex ℝ Q_S := Convex.linear_image (hΔ_S_conv S) liftVS
        have hQS_comp : IsCompact Q_S := (hΔ_S_comp S).image hliftVS_cont
        have hw_lift : liftVS w = (0, evalH w) := by
          refine Prod.ext (Subtype.ext ?_) rfl
          simp only [liftVS, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul]
          rw [Finset.sum_attach S fun A ↦ w A • (evenParityVertex n A - x)]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwΔ.2.2, one_smul]
          have hsum_eq : ∑ A ∈ S, w A • evenParityVertex n A = evalX w := by
            dsimp only [evalX]
            exact Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ by
              simp [hwΔ.2.1 A hA]
          rw [hsum_eq, hwx, sub_self]; rfl
        have hw_in_QS : (0, evalH w) ∈ Q_S := ⟨w, hwΔ, hw_lift⟩
        let pt : ℕ → (V_S × ℝ) := fun m ↦ (0, evalH w - 1 / ((m : ℝ) + 1))
        have hpt_notMem : ∀ m : ℕ, pt m ∉ Q_S := by
          rintro m ⟨u, huΔ, hu_eq⟩
          have hu0 : liftVS u = pt m := hu_eq
          have hu_fst : (∑ A ∈ S, u A • (evenParityVertex n A - x)) = 0 := by
            have h1 := congrArg (fun p : V_S × ℝ ↦ (p.1 : Fin n → ℝ)) hu0
            simpa [liftVS, pt, Submodule.coe_sum, SetLike.val_smul,
              Finset.sum_attach S fun A ↦ u A • (evenParityVertex n A - x)] using h1
          have hux : evalX u = x := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, huΔ.2.2,
              one_smul, sub_eq_zero] at hu_fst
            have hsum_u : ∑ A ∈ S, u A • evenParityVertex n A = evalX u := by
              dsimp only [evalX]
              exact Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ by
                simp [huΔ.2.1 A hA]
            rwa [hsum_u] at hu_fst
          have hu_snd : evalH u = evalH w - 1 / ((m : ℝ) + 1) := congrArg Prod.snd hu0
          have hle : evalH w ≤ evalH u := hw_min u huΔ hux
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        have hsep : ∀ m : ℕ, ∃ (L : StrongDual ℝ (V_S × ℝ)) (b : ℝ),
            L (pt m) < b ∧ ∀ q ∈ Q_S, b < L q := fun m ↦
          geometric_hahn_banach_point_closed hQS_conv hQS_comp.isClosed (hpt_notMem m)
        let L_seq : ℕ → StrongDual ℝ (V_S × ℝ) := fun m ↦ (hsep m).choose
        let b_seq : ℕ → ℝ := fun m ↦ (hsep m).choose_spec.choose
        have hL_lt : ∀ m : ℕ, L_seq m (pt m) < b_seq m := fun m ↦
          (hsep m).choose_spec.choose_spec.1
        have hL_gt : ∀ m : ℕ, ∀ q ∈ Q_S, b_seq m < L_seq m q := fun m ↦
          (hsep m).choose_spec.choose_spec.2
        have hL_ne : ∀ m : ℕ, L_seq m ≠ 0 := by
          intro m h0
          have h1 := (hL_lt m).trans (hL_gt m (0, evalH w) hw_in_QS)
          simp [h0] at h1
        let u_seq : ℕ → StrongDual ℝ (V_S × ℝ) := fun m ↦ ‖L_seq m‖⁻¹ • L_seq m
        have hu_sphere : ∀ m : ℕ, u_seq m ∈ Metric.sphere (0 : StrongDual ℝ (V_S × ℝ)) 1 := by
          intro m
          rw [mem_sphere_zero_iff_norm]
          simp only [u_seq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL_ne m))
        obtain ⟨u, hu_mem, φ, hφ_mono, hφ_lim⟩ :=
          (isCompact_sphere (0 : StrongDual ℝ (V_S × ℝ)) 1).tendsto_subseq hu_sphere
        have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
        have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hpt_lim : Filter.Tendsto (pt ∘ φ) Filter.atTop (nhds (0, evalH w)) := by
          have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1))
              Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          have h2 : Filter.Tendsto (fun m : ℕ ↦ evalH w - 1 / ((φ m : ℝ) + 1))
              Filter.atTop (nhds (evalH w)) := by
            simpa using tendsto_const_nhds.sub h1
          exact Filter.Tendsto.prodMk_nhds tendsto_const_nhds h2
        have heval_lim : ∀ {seqL : ℕ → StrongDual ℝ (V_S × ℝ)} {seqP : ℕ → V_S × ℝ}
            {L₀ : StrongDual ℝ (V_S × ℝ)} {P₀ : V_S × ℝ},
            Filter.Tendsto seqL Filter.atTop (nhds L₀) →
            Filter.Tendsto seqP Filter.atTop (nhds P₀) →
            Filter.Tendsto (fun m ↦ seqL m (seqP m)) Filter.atTop (nhds (L₀ P₀)) := by
          intro seqL seqP L₀ P₀ hL hP
          rw [Metric.tendsto_atTop] at hL hP ⊢
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := hP 1 zero_lt_one
          let B : ℝ := ‖P₀‖ + 1
          have hB_pos : 0 < B := by positivity
          obtain ⟨N₂, hN₂⟩ := hL (ε / (4 * B)) (by positivity)
          obtain ⟨N₃, hN₃⟩ := hP (ε / (4 * (‖L₀‖ + 1))) (by positivity)
          refine ⟨max N₁ (max N₂ N₃), fun m hm ↦ ?_⟩
          have hm1 : N₁ ≤ m := le_of_max_le_left hm
          have hm2 : N₂ ≤ m := le_of_max_le_left (le_of_max_le_right hm)
          have hm3 : N₃ ≤ m := le_of_max_le_right (le_of_max_le_right hm)
          have hPm_bound : ‖seqP m‖ ≤ B := by
            have h1 := norm_sub_norm_le (seqP m) P₀
            have h2 := (hN₁ m hm1).le
            rw [dist_eq_norm] at h2
            linarith
          have hdL : ‖seqL m - L₀‖ < ε / (4 * B) := by simpa [dist_eq_norm] using hN₂ m hm2
          have hdP : ‖seqP m - P₀‖ < ε / (4 * (‖L₀‖ + 1)) := by
            simpa [dist_eq_norm] using hN₃ m hm3
          rw [Real.dist_eq]
          have hdecomp : seqL m (seqP m) - L₀ P₀ =
              (seqL m - L₀) (seqP m) + L₀ (seqP m - P₀) := by
            simp [map_sub]
          have hle_half : |seqL m (seqP m) - L₀ P₀| ≤ ε / 2 := by
            calc |seqL m (seqP m) - L₀ P₀|
                ≤ |(seqL m - L₀) (seqP m)| + |L₀ (seqP m - P₀)| := by
                  rw [hdecomp]; exact abs_add_le _ _
              _ ≤ ‖seqL m - L₀‖ * ‖seqP m‖ + ‖L₀‖ * ‖seqP m - P₀‖ :=
                  add_le_add ((seqL m - L₀).le_opNorm _) (L₀.le_opNorm _)
              _ ≤ (ε / (4 * B)) * B + (‖L₀‖ + 1) * (ε / (4 * (‖L₀‖ + 1))) := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul hdL.le hPm_bound (norm_nonneg _) (by positivity)
                  · exact mul_le_mul (by linarith) hdP.le (norm_nonneg _) (by positivity)
              _ = ε / 2 := by field_simp [hB_pos.ne', (by positivity : ‖L₀‖ + 1 ≠ 0)]; ring
          exact hle_half.trans_lt (half_lt_self hε)
        have hu_min_QS : ∀ q ∈ Q_S, u (0, evalH w) ≤ u q := by
          intro q hq
          refine le_of_tendsto_of_tendsto (heval_lim hφ_lim hpt_lim)
            (heval_lim hφ_lim tendsto_const_nhds) (Filter.Eventually.of_forall fun m ↦ ?_)
          dsimp only [Function.comp_apply, u_seq]
          simp only [smul_apply, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
          exact ((hL_lt (φ m)).trans (hL_gt (φ m) q hq)).le
        have hu01_nonneg : 0 ≤ u (0, 1) := by
          have hle_m : ∀ m : ℕ, 0 ≤ u_seq (φ m) (0, 1) := by
            intro m
            have h1 : u_seq (φ m) (pt (φ m)) ≤ u_seq (φ m) (0, evalH w) := by
              dsimp only [u_seq]
              simp only [smul_apply, smul_eq_mul]
              exact mul_le_mul_of_nonneg_left
                ((hL_lt (φ m)).trans (hL_gt (φ m) (0, evalH w) hw_in_QS)).le
                (inv_nonneg.mpr (norm_nonneg _))
            have hpt_eq : pt (φ m) = (0, evalH w) - (1 / ((φ m : ℝ) + 1)) • (0, 1) := by
              ext i <;> simp [pt]
            rw [hpt_eq, map_sub, map_smul, smul_eq_mul] at h1
            have hpos : (0 : ℝ) < 1 / ((φ m : ℝ) + 1) := by positivity
            nlinarith
          exact ge_of_tendsto' (heval_lim hφ_lim tendsto_const_nhds) hle_m
        let u_fst : V_S →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ u (v, 0)
            map_add' := fun v₁ v₂ ↦ by
              have h : (v₁ + v₂, (0 : ℝ)) = (v₁, 0) + (v₂, 0) := Prod.ext rfl (add_zero 0).symm
              rw [h, map_add]
            map_smul' := fun r v ↦ by
              have h : (r • v, (0 : ℝ)) = r • (v, 0) := Prod.ext rfl (smul_zero r).symm
              rw [h, map_smul]; rfl }
        obtain ⟨ψ_ext, hψ_ext⟩ := LinearMap.exists_extend u_fst
        by_cases hu01_pos : 0 < u (0, 1)
        · let α : ℝ := (u (0, 1))⁻¹
          have hα_pos : 0 < α := inv_pos.mpr hu01_pos
          let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (-α) • ψ_ext
          let c : ℝ := α * u (0, evalH w) - ψ x
          have hψ_val : ∀ (A : EvenSubset n) (hA : A ∈ S), ψ (evenParityVertex n A) + c =
              -α * u (⟨evenParityVertex n A - x, hmem_VS A hA⟩, 0) + α * u (0, evalH w) := by
            intro A hA
            have hdiff : evenParityVertex n A = x + (evenParityVertex n A - x) := by abel
            have hext_A : ψ_ext (evenParityVertex n A - x) =
                u (⟨evenParityVertex n A - x, hmem_VS A hA⟩, 0) :=
              LinearMap.congr_fun hψ_ext ⟨evenParityVertex n A - x, hmem_VS A hA⟩
            dsimp only [ψ, c]
            nth_rw 1 [hdiff]
            rw [map_add, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
              smul_eq_mul, hext_A]
            ring
          have hle_S : ∀ A ∈ S, ψ (evenParityVertex n A) + c ≤ (subsetWeightH n A : ℝ) := by
            intro A hA
            let eA : EvenSubset n → ℝ := Pi.single A 1
            have hqA : (⟨evenParityVertex n A - x, hmem_VS A hA⟩, (subsetWeightH n A : ℝ)) ∈
                Q_S := by
              refine ⟨eA, ⟨fun B ↦ ?_, fun B hB ↦ ?_, ?_⟩, ?_⟩
              · simp only [eA, Pi.single_apply]; split_ifs <;> norm_num
              · by_cases hBA : B = A
                · exact absurd (hBA ▸ hA) hB
                · simp [eA, hBA]
              · simp [eA, Pi.single_apply, hA]
              · refine Prod.ext (Subtype.ext ?_) ?_
                · simp only [liftVS, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
                    SetLike.val_smul]
                  rw [Finset.sum_attach S fun B ↦ eA B • (evenParityVertex n B - x)]
                  simp [eA, Pi.single_apply, hA]
                · simp [liftVS, evalH, eA, Pi.single_apply]
            have hle_u := hu_min_QS _ hqA
            have hsplit : ((⟨evenParityVertex n A - x, hmem_VS A hA⟩,
                (subsetWeightH n A : ℝ)) : V_S × ℝ) =
                (⟨evenParityVertex n A - x, hmem_VS A hA⟩, (0 : ℝ)) +
                  (subsetWeightH n A : ℝ) • ((0 : V_S), (1 : ℝ)) := by
              ext i <;> simp
            rw [hsplit, map_add, map_smul, smul_eq_mul] at hle_u
            have hmul : α * u (0, evalH w) ≤
                α * (u (⟨evenParityVertex n A - x, hmem_VS A hA⟩, 0) +
                  (subsetWeightH n A : ℝ) * u (0, 1)) :=
              mul_le_mul_of_nonneg_left hle_u hα_pos.le
            have hcancel : α * ((subsetWeightH n A : ℝ) * u (0, 1)) =
                (subsetWeightH n A : ℝ) := by
              dsimp only [α]; field_simp [hu01_pos.ne']
            rw [hψ_val A hA]
            linarith
          have hsum_eq_H : ∑ A ∈ S, w A * (ψ (evenParityVertex n A) + c) = evalH w := by
            have h1 : ∑ A ∈ S, w A * (ψ (evenParityVertex n A) + c) = ψ x + c := by
              have hwx_S : ∑ A ∈ S, w A • evenParityVertex n A = x := by
                rw [← hwx]; dsimp only [evalX]
                exact Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ by
                  simp [hwΔ.2.1 A hA]
              calc
                ∑ A ∈ S, w A * (ψ (evenParityVertex n A) + c)
                    = (∑ A ∈ S, w A * ψ (evenParityVertex n A)) + (∑ A ∈ S, w A) * c := by
                  simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
                _ = ψ (∑ A ∈ S, w A • evenParityVertex n A) + c := by
                  rw [hwΔ.2.2, one_mul, map_sum]; simp [map_smul, smul_eq_mul]
                _ = ψ x + c := by rw [hwx_S]
            have h2 : ψ x + c = evalH w := by
              have h0_eq : u (0, evalH w) = evalH w * u (0, 1) := by
                have hsplit : ((0 : V_S), evalH w) = evalH w • ((0 : V_S), (1 : ℝ)) := by
                  ext i <;> simp
                rw [hsplit, map_smul, smul_eq_mul]
              dsimp only [c]
              rw [h0_eq]
              have hcancel0 : α * (evalH w * u (0, 1)) = evalH w := by
                dsimp only [α]; field_simp [hu01_pos.ne']
              linarith
            exact h1.trans h2
          have hevalH_S : ∑ A ∈ S, w A * (subsetWeightH n A : ℝ) = evalH w := by
            dsimp only [evalH]
            exact Finset.sum_subset (Finset.subset_univ S) fun A _ hA ↦ by
              simp [hwΔ.2.1 A hA]
          refine ⟨ψ, c, hle_S, fun A hA hwA ↦ ?_⟩
          have hterm := (Finset.sum_eq_sum_iff_of_le fun B hB ↦
            mul_le_mul_of_nonneg_left (hle_S B hB) (hwΔ.1 B)).mp
            (hsum_eq_H.trans hevalH_S.symm) A hA
          have hpos : 0 < w A := lt_of_le_of_ne (hwΔ.1 A) (Ne.symm hwA)
          exact mul_left_cancel₀ hpos.ne' hterm
        · have hu01_zero : u (0, 1) = 0 := le_antisymm (not_lt.mp hu01_pos) hu01_nonneg
          have hu_snd_zero : ∀ (v : V_S) (r : ℝ), u (v, r) = u (v, 0) := by
            intro v r
            have hsplit : (v, r) = (v, 0) + r • ((0 : V_S), (1 : ℝ)) := by ext i <;> simp
            rw [hsplit, map_add, map_smul, smul_eq_mul, hu01_zero, mul_zero, add_zero]
          have hu_nonneg_S : ∀ A ∈ S, 0 ≤ ψ_ext (evenParityVertex n A - x) := by
            intro A hA
            let eA : EvenSubset n → ℝ := Pi.single A 1
            have hqA : (⟨evenParityVertex n A - x, hmem_VS A hA⟩, (subsetWeightH n A : ℝ)) ∈
                Q_S := by
              refine ⟨eA, ⟨fun B ↦ ?_, fun B hB ↦ ?_, ?_⟩, ?_⟩
              · simp only [eA, Pi.single_apply]; split_ifs <;> norm_num
              · by_cases hBA : B = A
                · exact absurd (hBA ▸ hA) hB
                · simp [eA, hBA]
              · simp [eA, Pi.single_apply, hA]
              · refine Prod.ext (Subtype.ext ?_) ?_
                · simp only [liftVS, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
                    SetLike.val_smul]
                  rw [Finset.sum_attach S fun B ↦ eA B • (evenParityVertex n B - x)]
                  simp [eA, Pi.single_apply, hA]
                · simp [liftVS, evalH, eA, Pi.single_apply]
            have hle_u := hu_min_QS _ hqA
            have hzero0 : ((0 : V_S), (0 : ℝ)) = 0 := rfl
            rw [hu_snd_zero 0 (evalH w),
              hu_snd_zero ⟨evenParityVertex n A - x, hmem_VS A hA⟩ (subsetWeightH n A : ℝ),
              hzero0, map_zero] at hle_u
            have hext_A : ψ_ext (evenParityVertex n A - x) =
                u (⟨evenParityVertex n A - x, hmem_VS A hA⟩, 0) :=
              LinearMap.congr_fun hψ_ext ⟨evenParityVertex n A - x, hmem_VS A hA⟩
            rwa [hext_A]
          let S' : Finset (EvenSubset n) :=
            S.filter fun A ↦ ψ_ext (evenParityVertex n A - x) = 0
          have hS'_lt : S'.card < S.card := by
            by_contra hnot_lt
            have hS'_eq : S' = S :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
            have hspan_ker : V_S ≤ LinearMap.ker ψ_ext := by
              rw [Submodule.span_le]
              rintro _ ⟨A, hA, rfl⟩
              rw [SetLike.mem_coe, LinearMap.mem_ker]
              have hA' : A ∈ S' := hS'_eq.symm ▸ Finset.mem_coe.mp hA
              exact (Finset.mem_filter.mp hA').2
            have hu_zero : u = 0 := by
              apply ContinuousLinearMap.ext
              rintro ⟨v, r⟩
              rw [hu_snd_zero v r]
              have hcomp : u (v, 0) = ψ_ext v.1 :=
                (LinearMap.congr_fun hψ_ext v).symm
              rw [hcomp, zero_apply]
              exact hspan_ker v.2
            exact hu_ne hu_zero
          have hw_supp_S' : ∀ A ∉ S', w A = 0 := by
            intro A hA'
            by_cases hA : A ∈ S
            · have hsum_zero : ∑ B ∈ S, w B * ψ_ext (evenParityVertex n B - x) = 0 := by
                have hwx_S : ∑ B ∈ S, w B • (evenParityVertex n B - x) = 0 := by
                  have h1 := congrArg (fun p : V_S × ℝ ↦ (p.1 : Fin n → ℝ)) hw_lift
                  simpa [liftVS, Submodule.coe_sum, SetLike.val_smul,
                    Finset.sum_attach S fun B ↦ w B • (evenParityVertex n B - x)] using h1
                have h2 := congrArg ψ_ext hwx_S
                simpa [map_sum, map_smul, smul_eq_mul] using h2
              have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun B hB ↦
                mul_nonneg (hwΔ.1 B) (hu_nonneg_S B hB)).mp hsum_zero A hA
              rcases mul_eq_zero.mp hterm with hw0 | hψ0
              · exact hw0
              · exact absurd (Finset.mem_filter.mpr ⟨hA, hψ0⟩) hA'
            · exact hwΔ.2.1 A hA
          have hw_S' : w ∈ Δ_S S' := by
            refine ⟨hwΔ.1, hw_supp_S', ?_⟩
            rw [Finset.sum_subset (Finset.filter_subset _ S) fun A _ hA' ↦ hw_supp_S' A hA']
            exact hwΔ.2.2
          have hS'_ne : S'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have h1 := hw_S'.2.2
            simp [hemp] at h1
          obtain ⟨ψ', c', hle_S', heq_S'⟩ := ih S'.card (hcard ▸ hS'_lt) S' rfl hS'_ne w hw_S' hwx
            (fun w' hw' hwx' ↦ hw_min w' ⟨hw'.1,
              fun A hA ↦ hw'.2.1 A fun hA' ↦ hA (Finset.filter_subset _ S hA'),
              by rw [← Finset.sum_subset (Finset.filter_subset _ S) fun A _ hA' ↦ hw'.2.1 A hA']
                 exact hw'.2.2⟩ hwx')
          let diffSet : Finset (EvenSubset n) := S \ S'
          let δ : ℝ := if hne : diffSet.Nonempty then
            diffSet.inf' hne (fun A ↦ ψ_ext (evenParityVertex n A - x)) else 1
          have hδ_pos : 0 < δ := by
            dsimp only [δ]; split_ifs
            · rw [Finset.lt_inf'_iff]; intro A hA
              have hAS : A ∈ S := (Finset.mem_sdiff.mp hA).1
              have hnotS' : A ∉ S' := (Finset.mem_sdiff.mp hA).2
              have hne0 : ψ_ext (evenParityVertex n A - x) ≠ 0 :=
                fun h ↦ hnotS' (Finset.mem_filter.mpr ⟨hAS, h⟩)
              exact lt_of_le_of_ne (hu_nonneg_S A hAS) (Ne.symm hne0)
            · norm_num
          let M : ℝ := (S.sup' hSne fun A ↦
            |ψ' (evenParityVertex n A) + c' - (subsetWeightH n A : ℝ)|) + 1
          have hM_pos : 0 < M := by
            obtain ⟨A₁, hA₁⟩ := hSne
            have h1 := Finset.le_sup' (f := fun A ↦
              |ψ' (evenParityVertex n A) + c' - (subsetWeightH n A : ℝ)|) hA₁
            have h2 : 0 ≤ |ψ' (evenParityVertex n A₁) + c' - (subsetWeightH n A₁ : ℝ)| :=
              abs_nonneg _
            linarith
          let lam : ℝ := M / δ
          have hlam_pos : 0 < lam := div_pos hM_pos hδ_pos
          let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ψ' - lam • ψ_ext
          let c : ℝ := c' + lam * ψ_ext x
          have hψ_rel : ∀ A : EvenSubset n,
              ψ (evenParityVertex n A) + c =
                (ψ' (evenParityVertex n A) + c') - lam * ψ_ext (evenParityVertex n A - x) := by
            intro A
            dsimp only [ψ, c]
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub]
            ring
          refine ⟨ψ, c, fun A hA ↦ ?_, fun A hA hwA ↦ ?_⟩
          · rw [hψ_rel A]
            by_cases hAS' : A ∈ S'
            · have hψ0 := (Finset.mem_filter.mp hAS').2
              rw [hψ0, mul_zero, sub_zero]
              exact hle_S' A hAS'
            · have hAdiff : A ∈ diffSet := Finset.mem_sdiff.mpr ⟨hA, hAS'⟩
              have hne_diff : diffSet.Nonempty := ⟨A, hAdiff⟩
              have hδ_le : δ ≤ ψ_ext (evenParityVertex n A - x) := by
                dsimp only [δ]
                rw [dite_eq_left hne_diff]
                exact Finset.inf'_le _ hAdiff
              have hM_le : ψ' (evenParityVertex n A) + c' - (subsetWeightH n A : ℝ) ≤ M := by
                have h1 := Finset.le_sup' (f := fun B ↦
                  |ψ' (evenParityVertex n B) + c' - (subsetWeightH n B : ℝ)|) hA
                exact (le_abs_self _).trans (by linarith)
              have hmul : lam * δ ≤ lam * ψ_ext (evenParityVertex n A - x) :=
                mul_le_mul_of_nonneg_left hδ_le hlam_pos.le
              have hlam_mul : lam * δ = M := by
                dsimp only [lam]; field_simp [hδ_pos.ne']
              linarith
          · have hAS' : A ∈ S' := by
              by_contra hnotS'; exact hwA (hw_supp_S' A hnotS')
            rw [hψ_rel A, (Finset.mem_filter.mp hAS').2, mul_zero, sub_zero]
            exact heq_S' A hAS' hwA
  have : Nonempty (EvenSubset n) := ⟨⟨∅, Even.zero⟩⟩
  obtain ⟨ψ, c, hle_all, hsupp_eq⟩ :=
    hsupp_ind Finset.univ.card Finset.univ rfl Finset.univ_nonempty w₀
      ⟨hw₀_nonneg, fun _ h ↦ absurd (Finset.mem_univ _) h, hw₀_sum⟩ hw₀_eval
      (fun w' hw' hwx' ↦ hw₀_min w' hw'.1 hw'.2.2 hwx')
  exact ⟨ψ, c, fun A ↦ hle_all A (Finset.mem_univ A),
    fun A hwA ↦ hsupp_eq A (Finset.mem_univ A) hwA⟩

/-- The underlying space of `evenSortRegularTriangulation n` equals `evenParityPolytope n`. -/
theorem evenSortRegularTriangulation_space_eq (n : ℕ) :
    (evenSortRegularTriangulation n).space = evenParityPolytope n := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rw [Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    rw [evenParityPolytope_def]
    exact convexHull_mono (isRegular_evenSortRegularTriangulation n hs).subset hxs
  · intro x hx
    let Δ : Set (EvenSubset n → ℝ) :=
      { w | (∀ A : EvenSubset n, 0 ≤ w A) ∧ ∑ A : EvenSubset n, w A = 1 }
    have hΔ_conv : Convex ℝ Δ := by
      intro u hu v hv a b ha hb hab
      refine ⟨fun A ↦ add_nonneg (mul_nonneg ha (hu.1 A)) (mul_nonneg hb (hv.1 A)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hu.2, hv.2, mul_one]
      exact hab
    have hΔ_comp : IsCompact Δ := by
      have hcube : IsCompact (Set.pi Set.univ fun _ : EvenSubset n ↦ Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have heq : Δ = (Set.pi Set.univ fun _ : EvenSubset n ↦ Set.Icc (0 : ℝ) 1) ∩
          { w : EvenSubset n → ℝ | ∑ A : EvenSubset n, w A = 1 } := by
        ext w
        simp only [Δ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          Set.mem_Icc, forall_true_left]
        refine ⟨fun ⟨h0, hsum⟩ ↦ ⟨fun A ↦ ⟨h0 A, ?_⟩, hsum⟩, fun ⟨h01, hsum⟩ ↦
          ⟨fun A ↦ (h01 A).1, hsum⟩⟩
        calc w A ≤ ∑ B : EvenSubset n, w B :=
              Finset.single_le_sum (fun B _ ↦ h0 B) (Finset.mem_univ A)
          _ = 1 := hsum
      rw [heq]
      refine hcube.inter_right (isClosed_eq ?_ continuous_const)
      have hcont_sum : ∀ s : Finset (EvenSubset n),
          Continuous fun w : EvenSubset n → ℝ ↦ ∑ A ∈ s, w A := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuous_apply a).add ih
      exact hcont_sum Finset.univ
    let evalX : (EvenSubset n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w ↦ ∑ A : EvenSubset n, w A • evenParityVertex n A
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by simp [smul_smul, Finset.smul_sum] }
    let evalH : (EvenSubset n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ A : EvenSubset n, w A * (subsetWeightH n A : ℝ)
        map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hevalX_cont : Continuous evalX :=
      continuous_pi fun i ↦ by
        simp only [evalX, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        have hcont : ∀ s : Finset (EvenSubset n),
            Continuous fun w : EvenSubset n → ℝ ↦ ∑ A ∈ s, w A * evenParityVertex n A i := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((continuous_apply a).mul continuous_const).add ih
        exact hcont Finset.univ
    have hevalH_cont : Continuous evalH := by
      have hcont : ∀ s : Finset (EvenSubset n),
          Continuous fun w : EvenSubset n → ℝ ↦ ∑ A ∈ s, w A * (subsetWeightH n A : ℝ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((continuous_apply a).mul continuous_const).add ih
      exact hcont Finset.univ
    have hconv : evenParityPolytope n = evalX '' Δ := by
      apply Set.Subset.antisymm
      · rw [evenParityPolytope_def, evenParityVertexSet_def]
        refine convexHull_min ?_ (Convex.linear_image hΔ_conv evalX)
        rintro _ ⟨A, rfl⟩
        refine ⟨Pi.single A 1, ?_, ?_⟩
        · refine ⟨fun B ↦ ?_, by simp⟩
          simp only [Pi.single_apply]; split_ifs <;> norm_num
        · simp [evalX]
      · rintro _ ⟨w, hw, rfl⟩
        rw [evenParityPolytope_def, evenParityVertexSet_def,
          convexHull_range_eq_exists_affineCombination]
        refine ⟨Finset.univ, w, fun A _ ↦ hw.1 A, hw.2, ?_⟩
        simp [evalX, Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
    let K_x : Set (EvenSubset n → ℝ) := Δ ∩ evalX ⁻¹' {x}
    have hK_ne : K_x.Nonempty := by
      rw [hconv] at hx
      obtain ⟨w, hwΔ, hwx⟩ := hx
      exact ⟨w, hwΔ, hwx⟩
    have hK_comp : IsCompact K_x :=
      hΔ_comp.inter_right (isClosed_singleton.preimage hevalX_cont)
    obtain ⟨w₀, hw₀K, hw₀_min⟩ :=
      hK_comp.exists_isMinOn hK_ne hevalH_cont.continuousOn
    obtain ⟨ψ, c, hle_all, hsupp_eq⟩ :=
      exists_supporting_functional_of_isMinOn x w₀ hw₀K.1.1 hw₀K.1.2 hw₀K.2
        (fun w hw1 hw2 hwx ↦ hw₀_min ⟨⟨hw1, hw2⟩, hwx⟩)
    have hex_A₀ : ∃ A₀ : EvenSubset n, w₀ A₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hw₀K.1.2
      simp [hall] at h0
    obtain ⟨A₀, hA₀⟩ := hex_A₀
    have hA₀_eq : ψ (evenParityVertex n A₀) + c = (subsetWeightH n A₀ : ℝ) :=
      hsupp_eq A₀ hA₀
    let sFace : Finset (Fin n → ℝ) :=
      (Finset.univ.filter fun A : EvenSubset n ↦
        ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)).image (evenParityVertex n)
    have hsFace_reg : IsRegularLowerFace n sFace := by
      refine (isRegularLowerFace_iff _).mpr ⟨?_, ψ, c, hle_all, fun A ↦ ?_⟩
      · intro y hy
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [evenParityVertexSet_def]; exact ⟨A, rfl⟩
      · simp only [sFace, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨B, hB, hBA⟩ ↦ (evenParityVertex_injective n hBA) ▸ hB,
          fun hA ↦ ⟨A, hA, rfl⟩⟩
    have hsFace_ne : sFace.Nonempty :=
      ⟨evenParityVertex n A₀, Finset.mem_image.mpr
        ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ A₀, hA₀_eq⟩, rfl⟩⟩
    rw [Geometry.SimplicialComplex.mem_space_iff]
    refine ⟨sFace,
      (mem_faces_evenSortRegularTriangulation_iff n).mpr ⟨hsFace_reg, hsFace_ne⟩, ?_⟩
    rw [Finset.convexHull_eq]
    have hex_pre : ∀ y ∈ evenParityVertexSet n,
        ∃ A : EvenSubset n, evenParityVertex n A = y := fun _ hy ↦ by
      rwa [evenParityVertexSet_def] at hy
    let wVert : (Fin n → ℝ) → ℝ := fun y ↦
      if hy : y ∈ evenParityVertexSet n then w₀ (hex_pre y hy).choose else 0
    have hsum_eq : ∑ y ∈ sFace, wVert y = 1 := by
      have h1 : ∑ y ∈ sFace, wVert y = ∑ A : EvenSubset n, w₀ A := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun A : EvenSubset n ↦
            ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)))]
        · refine (Finset.sum_bij (fun A _ ↦ evenParityVertex n A)
            (fun A hA ↦ Finset.mem_image.mpr ⟨A, hA, rfl⟩)
            (fun _ _ _ _ h ↦ evenParityVertex_injective n h)
            (fun y hy ↦ let ⟨A, hA, hAy⟩ := Finset.mem_image.mp hy; ⟨A, hA, hAy⟩)
            (fun A _ ↦ ?_)).symm
          have hv : evenParityVertex n A ∈ evenParityVertexSet n := by
            rw [evenParityVertexSet_def]; exact ⟨A, rfl⟩
          dsimp only [wVert]
          rw [dite_eq_left hv]
          congr 1
          exact evenParityVertex_injective n (hex_pre _ hv).choose_spec.symm
        · intro A _ hA; by_contra hwA
          exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hsupp_eq A hwA⟩)
      exact h1.trans hw₀K.1.2
    refine ⟨wVert, fun y _ ↦ ?_, hsum_eq, ?_⟩
    · dsimp only [wVert]; split_ifs with hy
      · exact hw₀K.1.1 (hex_pre y hy).choose
      · exact le_rfl
    · have hevalX_w₀ : evalX w₀ = ∑ A : EvenSubset n, w₀ A • evenParityVertex n A := rfl
      rw [Finset.centerMass_eq_of_sum_1 sFace id hsum_eq, ← hw₀K.2, hevalX_w₀]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun A : EvenSubset n ↦
          ψ (evenParityVertex n A) + c = (subsetWeightH n A : ℝ)))]
      · refine (Finset.sum_bij (fun A _ ↦ evenParityVertex n A)
          (fun A hA ↦ Finset.mem_image.mpr ⟨A, hA, rfl⟩)
          (fun _ _ _ _ h ↦ evenParityVertex_injective n h)
          (fun y hy ↦ let ⟨A, hA, hAy⟩ := Finset.mem_image.mp hy; ⟨A, hA, hAy⟩)
          (fun A _ ↦ ?_)).symm
        have hv : evenParityVertex n A ∈ evenParityVertexSet n := by
          rw [evenParityVertexSet_def]; exact ⟨A, rfl⟩
        dsimp only [wVert]
        rw [dite_eq_left hv]
        have hchoose : (hex_pre _ hv).choose = A :=
          evenParityVertex_injective n (hex_pre _ hv).choose_spec
        rw [hchoose]; rfl
      · intro A _ hA
        have hwA : w₀ A = 0 := by
          by_contra hwA
          exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hsupp_eq A hwA⟩)
        simp [hwA]

end Papers.arxiv_2609_11512
