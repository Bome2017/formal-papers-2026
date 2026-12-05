module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.EuclideanPlane

/-!
# Euclidean Plane Tensor Basis and Coordinate Obstruction Formulas

This module establishes the coordinate-basis extensionality, repeated-covector formulas for
`planeSymmTensor`, momentum-coordinate formulas for `BundleMapOverId`, and general basis
evaluations for `foulingObstruction euclideanMetric2 (planeSymmTensor c)` and
`contractFirst (dV) (planeSymmTensor c)` on `(E^2, dx^2 + dy^2)`.

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): coordinate framework
  supporting Section 5 (lines 968–1221).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply)
open ContravariantTensor (ext_evalForms)
open scoped ContDiff Manifold Topology

section PlaneBasis

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "Ω¹E²" =>
  SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1
local notation "𝒯E²" =>
  ContravariantTensor 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

/-- Two `(k, 0)`-tensors on `E^2` agree if they agree on all basis tuples `(dx, dy)^k`. -/
theorem plane_ext_evalForms {k : ℕ} {S T : 𝒯E² k}
    (h : ∀ b : Fin k → Bool,
      evalForms S (fun j ↦ planeBasisForm (b j)) =
        evalForms T (fun j ↦ planeBasisForm (b j))) : S = T := by
  rw [ext_evalForms]
  suffices hrec : ∀ n ≤ k, ∀ α : Fin k → Ω¹E²,
      (∀ j : Fin k, n ≤ j.val → ∃ b : Bool, α j = planeBasisForm b) →
      evalForms S α = evalForms T α from
    fun α ↦ hrec k le_rfl α fun j _ ↦ absurd j.isLt (by omega)
  intro n; induction n with
  | zero =>
    intro _ α hα; choose b hb using fun j ↦ hα j (Nat.zero_le _)
    rw [show α = fun j ↦ planeBasisForm (b j) from funext hb]; exact h b
  | succ m ih =>
    intro hm α hα; let j₀ : Fin k := ⟨m, hm⟩
    have hex : α j₀ = evalVectorField (α j₀) vecX • dxForm +
        evalVectorField (α j₀) vecY • dyForm := oneForm_eq_coord (α j₀)
    have hs : ∀ U : 𝒯E² k, evalForms U α =
        evalVectorField (α j₀) vecX * evalForms U (Function.update α j₀ dxForm) +
          evalVectorField (α j₀) vecY * evalForms U (Function.update α j₀ dyForm) := fun U ↦ by
      conv_lhs => rw [← Function.update_eq_self j₀ α, hex]
      rw [evalForms_update_add, evalForms_update_smul_contMDiffMap,
        evalForms_update_smul_contMDiffMap]
    have hupd (b₀ : Bool) : ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ (planeBasisForm b₀) j = planeBasisForm b := fun j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨b₀, Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    rw [hs S, hs T, ih (by omega) _ (by simpa using hupd false),
      ih (by omega) _ (by simpa using hupd true)]

theorem plane_evalForms_eq_zero_of_basis {k : ℕ} {T : 𝒯E² k}
    (h : ∀ b : Fin k → Bool, evalForms T (fun j ↦ planeBasisForm (b j)) = 0) : T = 0 :=
  plane_ext_evalForms fun b ↦ (h b).trans (evalForms_zero _).symm

theorem isConst_of_partial_eq_zero {f : C^∞⟮I₂, E²; ℝ⟯}
    (hx : partialX f = 0) (hy : partialY f = 0) : ∃ c : ℝ, f = constFun c :=
  (exists_const_iff_partialX_partialY_eq_zero f).mp ⟨hx, hy⟩

theorem partial_eq_zero_of_smul_eq_zero {c : ℝ} {f : C^∞⟮I₂, E²; ℝ⟯}
    (h : c • f = 0) (hc : c ≠ 0) : f = 0 := by
  ext q; have hq := congrArg (· q) h
  simpa [smul_eq_mul, hc] using hq

theorem eq_zero_of_lin2 {a₁ b₁ a₂ b₂ : ℝ} {f g : C^∞⟮I₂, E²; ℝ⟯}
    (h1 : a₁ • f + b₁ • g = 0) (h2 : a₂ • f + b₂ • g = 0)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hb₂ : b₂ ≠ 0) : f = 0 ∧ g = 0 := by
  have hf : f = 0 := by
    ext q
    have hq1 := congrArg (· q) h1; have hq2 := congrArg (· q) h2
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply, smul_eq_mul] at hq1 hq2 ⊢
    have hmul : (a₁ * b₂ - a₂ * b₁) * f q = 0 := by linear_combination b₂ * hq1 - b₁ * hq2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  refine ⟨hf, partial_eq_zero_of_smul_eq_zero (by simpa [hf] using h2) hb₂⟩

theorem d_eval_coord (V : C^∞⟮I₂, E²; ℝ⟯) {k : ℕ} (T : 𝒯E² (k + 1))
    (β : Fin k → Ω¹E²) :
    evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V)) T) β =
      partialX V * evalForms T (Fin.cons dxForm β) +
        partialY V * evalForms T (Fin.cons dyForm β) := by
  rw [mextDeriv_ofFunction_eq_coord V, contractFirst_add_left,
    contractFirst_smul_contMDiffMap_left, contractFirst_smul_contMDiffMap_left,
    evalForms_add, evalForms_smul_contMDiffMap, evalForms_smul_contMDiffMap,
    evalForms_contractFirst, evalForms_contractFirst]

/-! ### Coordinate bundle-map evaluation helpers -/

theorem px_bundleMapOfTensor_apply {k : ℕ} (T : 𝒯E² (k + 1))
    (α : CotangentBundle I₂ E²) :
    px (bundleMapOfTensor euclideanMetric2 T α) =
      (bundleMapOfTensor euclideanMetric2 T).fiberMap α (vecX α.proj) := by
  rw [px_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem py_bundleMapOfTensor_apply {k : ℕ} (T : 𝒯E² (k + 1))
    (α : CotangentBundle I₂ E²) :
    py (bundleMapOfTensor euclideanMetric2 T α) =
      (bundleMapOfTensor euclideanMetric2 T).fiberMap α (vecY α.proj) := by
  rw [py_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem px_bundleMapOverId_apply (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) :
    px (Ψ α) = Ψ.fiberMap α (vecX α.proj) := by
  rw [px_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem py_bundleMapOverId_apply (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) :
    py (Ψ α) = Ψ.fiberMap α (vecY α.proj) := by
  rw [py_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem bundleMapOverId_fiberMap_eq_coord (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) :
    Ψ.fiberMap α =
      px (Ψ α) • degreeOneEquiv dxForm α.proj +
        py (Ψ α) • degreeOneEquiv dyForm α.proj := by
  rw [px_bundleMapOverId_apply, py_bundleMapOverId_apply]
  exact covector_eq_coord α.proj (Ψ.fiberMap α)

theorem euclideanMetric2_vecX (q : E²) :
    euclideanMetric2 q (vecX q) = degreeOneEquiv dxForm q := by
  ext v; rw [euclideanMetric2_apply, degreeOneEquiv_dxForm_apply]
  exact inner_vecX_left q (v : E²)

theorem euclideanMetric2_vecY (q : E²) :
    euclideanMetric2 q (vecY q) = degreeOneEquiv dyForm q := by
  ext v; rw [euclideanMetric2_apply, degreeOneEquiv_dyForm_apply]
  exact inner_vecY_left q (v : E²)

private theorem planeSymmTensor_zero (c : Fin 1 → C^∞⟮I₂, E²; ℝ⟯) (q : E²)
    (ξ : Fin 0 → TangentSpace I₂ q →L[ℝ] ℝ) :
    planeSymmTensor c q ξ = c 0 q := by
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  have hprod : (∏ j : Fin 0, if j ∈ (∅ : Finset (Fin 0)) then ξ j (vecY q) else ξ j (vecX q)) =
      1 := Fintype.prod_empty _
  rw [planeSymmTensor_apply, hu, Finset.sum_singleton, hprod, mul_one]; rfl

theorem planeSymmTensor_snoc {k : ℕ} (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯) (q : E²)
    (ξ : Fin k → TangentSpace I₂ q →L[ℝ] ℝ) (η : TangentSpace I₂ q →L[ℝ] ℝ) :
    planeSymmTensor c q (Fin.snoc (α := fun _ ↦ TangentSpace I₂ q →L[ℝ] ℝ) ξ η) =
      planeSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val, by omega⟩) q ξ * η (vecX q) +
        planeSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val + 1, by omega⟩) q ξ * η (vecY q) := by
  rw [planeSymmTensor_apply, planeSymmTensor_apply, planeSymmTensor_apply, Finset.sum_mul,
    Finset.sum_mul]
  let e : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  let ξs := Fin.snoc (α := fun _ ↦ TangentSpace I₂ q →L[ℝ] ℝ) ξ η
  have hnot_last : ∀ t : Finset (Fin k), Fin.last k ∉ t.map e := fun t ht ↦ by
    rcases Finset.mem_map.mp ht with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin (k + 1)))) (fun s ↦ Fin.last k ∉ s)
    (fun s ↦ c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin _))⟩ q *
      ∏ j : Fin (k + 1), if j ∈ s then ξs j (vecY q) else ξs j (vecX q))).symm
  rw [hsplit]
  congr 1
  · refine (Finset.sum_bij (fun t _ ↦ t.map e)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_last t⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective e h) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      ext j; refine Fin.lastCases ?_ (fun i ↦ by simp [e]) j
      simp [(Finset.mem_filter.mp hs).2, hnot_last]
    · have hc : c ⟨(t.map e).card, Nat.lt_succ_of_le
          ((t.map e).card_le_univ.trans_eq (Fintype.card_fin _))⟩ =
          c ⟨t.card, Nat.lt_succ_of_le (Nat.le_succ_of_le
            (t.card_le_univ.trans_eq (Fintype.card_fin _)))⟩ :=
        congrArg c (Fin.ext (Finset.card_map _))
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ t.map e then
          ξs (Fin.castSucc i) (vecY q) else ξs (Fin.castSucc i) (vecX q)) =
          ∏ i : Fin k, if i ∈ t then ξ i (vecY q) else ξ i (vecX q) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hm : (Fin.castSucc i ∈ t.map e) ↔ i ∈ t := by simp [e]
          have hcs : ξs (Fin.castSucc i) = ξ i := Fin.snoc_castSucc _ _ _
          simp [hm, hcs]
      rw [Fin.prod_univ_castSucc, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_last t)), hc, hp,
        show ξs (Fin.last k) = η from Fin.snoc_last _ _]; ring
  · refine (Finset.sum_bij (fun t _ ↦ insert (Fin.last k) (t.map e))
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩)
      (fun t₁ _ t₂ _ h ↦ Finset.map_injective e ?_) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · have h1 := Finset.erase_insert (hnot_last t₁)
      have h2 := Finset.erase_insert (hnot_last t₂)
      rw [h, h2] at h1; exact h1.symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      have hlast : Fin.last k ∈ s := not_not.mp (Finset.mem_filter.mp hs).2
      ext j; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp [e, Fin.castSucc_ne_last]) j
    · have hc : c ⟨(insert (Fin.last k) (t.map e)).card, Nat.lt_succ_of_le
          ((insert (Fin.last k) (t.map e)).card_le_univ.trans_eq (Fintype.card_fin _))⟩ =
          c ⟨t.card + 1, by
            have := t.card_le_univ.trans_eq (Fintype.card_fin k); omega⟩ :=
        congrArg c (Fin.ext ((Finset.card_insert_of_notMem (hnot_last t)).trans
          (congrArg (· + 1) (Finset.card_map _))))
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ insert (Fin.last k) (t.map e) then
          ξs (Fin.castSucc i) (vecY q) else ξs (Fin.castSucc i) (vecX q)) =
          ∏ i : Fin k, if i ∈ t then ξ i (vecY q) else ξ i (vecX q) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hm : (Fin.castSucc i ∈ insert (Fin.last k) (t.map e)) ↔ i ∈ t := by
            simp [e, Fin.castSucc_ne_last]
          have hcs : ξs (Fin.castSucc i) = ξ i := Fin.snoc_castSucc _ _ _
          simp [hm, hcs]
      rw [Fin.prod_univ_castSucc,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self _ _) h),
        hc, hp, show ξs (Fin.last k) = η from Fin.snoc_last _ _]; ring

theorem planeSymmTensor_snoc_dx {k : ℕ} (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯)
    (q : E²) (ξ : Fin k → TangentSpace I₂ q →L[ℝ] ℝ) :
    planeSymmTensor c q
        (Fin.snoc (α := fun _ ↦ TangentSpace I₂ q →L[ℝ] ℝ) ξ (degreeOneEquiv dxForm q)) =
      planeSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val, by omega⟩) q ξ := by
  rw [planeSymmTensor_snoc, degreeOneEquiv_dxForm_apply, degreeOneEquiv_dxForm_apply,
    proj_zero_vecX, proj_zero_vecY]; ring

theorem planeSymmTensor_snoc_dy {k : ℕ} (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯)
    (q : E²) (ξ : Fin k → TangentSpace I₂ q →L[ℝ] ℝ) :
    planeSymmTensor c q
        (Fin.snoc (α := fun _ ↦ TangentSpace I₂ q →L[ℝ] ℝ) ξ (degreeOneEquiv dyForm q)) =
      planeSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val + 1, by omega⟩) q ξ := by
  rw [planeSymmTensor_snoc, degreeOneEquiv_dyForm_apply, degreeOneEquiv_dyForm_apply,
    proj_one_vecX, proj_one_vecY]; ring

theorem planeSymmTensor_repeat1 (A B : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    planeSymmTensor ![A, B] α.proj (fun _ : Fin 1 ↦ α.2) =
      A α.proj * px α + B α.proj * py α := by
  have hs : (fun _ : Fin 1 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I₂ α.proj →L[ℝ] ℝ) Fin.elim0 α.2 := by
    ext j; fin_cases j; rfl
  rw [hs, planeSymmTensor_snoc, planeSymmTensor_zero, planeSymmTensor_zero, ← px_apply, ← py_apply]
  rfl

theorem planeSymmTensor_repeat2 (A B C : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    planeSymmTensor ![A, B, C] α.proj (fun _ : Fin 2 ↦ α.2) =
      A α.proj * px α ^ 2 + 2 * B α.proj * px α * py α + C α.proj * py α ^ 2 := by
  have hs : (fun _ : Fin 2 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I₂ α.proj →L[ℝ] ℝ) (fun _ : Fin 1 ↦ α.2) α.2 := by
    ext j; fin_cases j <;> rfl
  rw [hs, planeSymmTensor_snoc,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val, by omega⟩) = ![A, B] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val + 1, by omega⟩) = ![B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    planeSymmTensor_repeat1, planeSymmTensor_repeat1, ← px_apply, ← py_apply]; ring

theorem planeSymmTensor_repeat3 (A B C D : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    planeSymmTensor ![A, B, C, D] α.proj (fun _ : Fin 3 ↦ α.2) =
      A α.proj * px α ^ 3 + 3 * B α.proj * px α ^ 2 * py α +
        3 * C α.proj * px α * py α ^ 2 + D α.proj * py α ^ 3 := by
  have hs : (fun _ : Fin 3 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I₂ α.proj →L[ℝ] ℝ) (fun _ : Fin 2 ↦ α.2) α.2 := by
    ext j; fin_cases j <;> rfl
  rw [hs, planeSymmTensor_snoc,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val, by omega⟩) = ![A, B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val + 1, by omega⟩) = ![B, C, D] from
      funext fun m ↦ by fin_cases m <;> rfl,
    planeSymmTensor_repeat2, planeSymmTensor_repeat2, ← px_apply, ← py_apply]; ring

/-! ### General basis formulas for `R_T` and `i_{dV} T` -/

/-- Closed coordinate basis evaluation formula for `R_T` when `T = planeSymmTensor c` (`k ≥ 1`).
Letting `m` be the count of `true` (`dy`) entries in `Fin.tail b`, `R_T` evaluates to
`(k - m) ∂_x(c m) + m ∂_y(c (m - 1))` when `b 0 = false` (`dx`), and
`(k + 1 - m) ∂_x(c (min (m + 1) (k + 1))) + (m - 1) ∂_y(c m)` when `b 0 = true` (`dy`). -/
theorem evalForms_foulingObstruction_planeSymmTensor {k : ℕ}
    (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯) (b : Fin (k + 2) → Bool) :
    let m : ℕ := (Finset.univ.filter (fun i : Fin (k + 1) ↦ b i.succ = true)).card
    evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor c))
        (fun j ↦ planeBasisForm (b j)) =
      if b 0 = false then
        ((k : ℝ) - m) • partialX (c ⟨m, Nat.lt_succ_of_le
            ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _))⟩) +
          (m : ℝ) • partialY (c ⟨m - 1, Nat.lt_succ_of_le
            ((Nat.sub_le _ 1).trans ((Finset.card_filter_le _ _).trans_eq
              (Fintype.card_fin _)))⟩)
      else
        ((k + 1 : ℝ) - m) • partialX (c ⟨min (m + 1) (k + 1), by omega⟩) +
          ((m : ℝ) - 1) • partialY (c ⟨m, Nat.lt_succ_of_le
            ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _))⟩) := by
  intro m
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i : Fin (k + 1) ↦ b i.succ = true)
  have hm : m ≤ k + 1 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hlt : ∀ f : Fin (k + 1) → Bool,
      (Finset.univ.filter (fun j : Fin (k + 1) ↦ f j = true)).card < k + 2 := fun f ↦
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _))
  have hS_not : (Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬ b i.succ = true)).card =
      k + 1 - m := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin (k + 1) ↦ b i.succ = true)
    rw [Finset.card_univ, Fintype.card_fin] at hc; change m + _ = k + 1 at hc; omega
  have hupd_eq (i : Fin (k + 1)) :
      Function.update (Fin.tail fun j : Fin (k + 2) ↦ planeBasisForm (b j)) i
        (planeBasisForm (b 0)) =
      fun j : Fin (k + 1) ↦
        planeBasisForm (Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j) := by
    ext j; by_cases h : j = i <;> simp [h, Fin.tail]
  have hmem_card {i : Fin (k + 1)} (hi : i ∈ S) :
      (Finset.univ.filter (fun j : Fin (k + 1) ↦
        Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card =
        if b 0 = false then m - 1 else m := by
    cases hb0 : b 0
    · have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i false j = true) = S.erase i := by
        ext j; by_cases hj : j = i <;> simp [S, hj]
      rw [hfilt, Finset.card_erase_of_mem hi]; rfl
    · have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i true j = true) = S := by
        ext j; by_cases hj : j = i
        · subst hj; simp [S, (Finset.mem_filter.mp hi).2]
        · simp [S, hj]
      rw [hfilt]; rfl
  have hnmem_card {i : Fin (k + 1)} (hi : i ∉ S) :
      (Finset.univ.filter (fun j : Fin (k + 1) ↦
        Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card =
        if b 0 = false then m else min (m + 1) (k + 1) := by
    have hbi : b i.succ = false := by
      cases h : b i.succ
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
    cases hb0 : b 0
    · have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i false j = true) = S := by
        ext j; by_cases hj : j = i
        · subst hj; simp [S, hbi]
        · simp [S, hj]
      rw [hfilt]; rfl
    · have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ hi (h ▸ Finset.mem_univ i)⟩
      have hm_lt : m < k + 1 := (Finset.card_lt_card hss).trans_eq (Fintype.card_fin _)
      have hfilt : Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i true j = true) = insert i S := by
        ext j; by_cases hj : j = i
        · subst hj; simp [S]
        · simp [S, hj]
      rw [hfilt, Finset.card_insert_of_notMem hi, min_eq_left (by omega : m + 1 ≤ k + 1)]; rfl
  rw [evalForms_foulingObstruction_basis]
  simp_rw [hupd_eq, show (Fin.tail fun j : Fin (k + 2) ↦ planeBasisForm (b j)) =
      fun j : Fin (k + 1) ↦ planeBasisForm (b j.succ) from rfl, evalForms_planeSymmTensor_basis]
  ext q
  rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k + 1)))
      (fun i ↦ b i.succ = true)]
  let n₁ : Fin (k + 2) := ⟨if b 0 = false then m - 1 else m, by split_ifs <;> omega⟩
  let n₂ : Fin (k + 2) := ⟨if b 0 = false then m else min (m + 1) (k + 1), by split_ifs <;> omega⟩
  have h1 : Finset.sum (Finset.univ.filter (fun i : Fin (k + 1) ↦ b i.succ = true))
        (fun i ↦ planeBasisDeriv (b i.succ)
          (c ⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
            Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
            hlt _⟩) q) =
      (m : ℝ) * partialY (c n₁) q := by
    have hc : Finset.sum S (fun i ↦ planeBasisDeriv (b i.succ)
          (c ⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
            Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
            hlt _⟩) q) =
        Finset.sum S (fun _ ↦ partialY (c n₁) q) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfin : (⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
          hlt _⟩ : Fin (k + 2)) = n₁ := Fin.ext (hmem_card hi)
      rw [(Finset.mem_filter.mp hi).2, planeBasisDeriv_true, hfin]
    change Finset.sum S _ = _; rw [hc, Finset.sum_const, nsmul_eq_mul]
  have h2 : Finset.sum (Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬ b i.succ = true))
        (fun i ↦ planeBasisDeriv (b i.succ)
          (c ⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
            Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
            hlt _⟩) q) =
      ((k + 1 - m : ℕ) : ℝ) * partialX (c n₂) q := by
    have hc : Finset.sum (Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬ b i.succ = true))
          (fun i ↦ planeBasisDeriv (b i.succ)
            (c ⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
              Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
              hlt _⟩) q) =
        Finset.sum (Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬ b i.succ = true))
          (fun _ ↦ partialX (c n₂) q) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ S := fun hm' ↦ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hm').2
      have hbi : b i.succ = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      have hfin : (⟨(Finset.univ.filter (fun j : Fin (k + 1) ↦
          Function.update (fun r : Fin (k + 1) ↦ b r.succ) i (b 0) j = true)).card,
          hlt _⟩ : Fin (k + 2)) = n₂ := Fin.ext (hnmem_card hni)
      rw [hbi, planeBasisDeriv_false, hfin]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hS_not]
  change (Finset.sum (Finset.univ.filter (fun i : Fin (k + 1) ↦ b i.succ = true)) _ +
    Finset.sum _ _) - planeBasisDeriv (b 0) (c ⟨m, hlt _⟩) q = _
  rw [h1, h2, Nat.cast_sub hm]
  cases hb0 : b 0
  · dsimp only [n₁, n₂]
    simp only [hb0, ↓reduceIte, planeBasisDeriv_false,
      ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  · dsimp only [n₁, n₂]
    simp only [hb0, Bool.true_eq_false, ↓reduceIte, planeBasisDeriv_true,
      ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring

theorem eval_RT_at {k : ℕ} (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯)
    (α : Fin (k + 2) → Ω¹E²) (b : Fin (k + 2) → Bool) (m : ℕ)
    (hα : α = fun j ↦ planeBasisForm (b j))
    (hm : (Finset.univ.filter (fun i : Fin (k + 1) ↦ b i.succ = true)).card = m)
    {rhs : C^∞⟮I₂, E²; ℝ⟯}
    (hrhs : (if b 0 = false then
        ((k : ℝ) - m) • partialX (c ⟨m, by
            have := (Finset.card_filter_le Finset.univ
              (fun i : Fin (k + 1) ↦ b i.succ = true)).trans_eq (Fintype.card_fin _)
            omega⟩) +
          (m : ℝ) • partialY (c ⟨m - 1, by
            have := (Finset.card_filter_le Finset.univ
              (fun i : Fin (k + 1) ↦ b i.succ = true)).trans_eq (Fintype.card_fin _)
            omega⟩)
      else
        ((k + 1 : ℝ) - m) • partialX (c ⟨min (m + 1) (k + 1), by omega⟩) +
          ((m : ℝ) - 1) • partialY (c ⟨m, by
            have := (Finset.card_filter_le Finset.univ
              (fun i : Fin (k + 1) ↦ b i.succ = true)).trans_eq (Fintype.card_fin _)
            omega⟩)) = rhs) :
    evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor c)) α = rhs := by
  subst hα hm; exact (evalForms_foulingObstruction_planeSymmTensor c b).trans hrhs

theorem foulingObstruction_planeSymmTensor_const {k : ℕ} (a : Fin (k + 2) → ℝ) :
    foulingObstruction euclideanMetric2 (planeSymmTensor fun m ↦ constFun (a m)) = 0 := by
  refine plane_evalForms_eq_zero_of_basis fun b ↦ ?_
  rw [evalForms_foulingObstruction_planeSymmTensor]
  split_ifs <;> simp

theorem evalForms_contractFirst_planeSymmTensor {k : ℕ} (V : C^∞⟮I₂, E²; ℝ⟯)
    (c : Fin (k + 2) → C^∞⟮I₂, E²; ℝ⟯) (b : Fin k → Bool) :
    let m : ℕ := (Finset.univ.filter (fun j : Fin k ↦ b j = true)).card
    evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V)) (planeSymmTensor c))
        (fun j ↦ planeBasisForm (b j)) =
      partialX V * c ⟨m, (Nat.lt_succ_of_le
          ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _))).trans_le (by omega)⟩ +
        partialY V * c ⟨m + 1, Nat.lt_succ_of_le (Nat.succ_le_succ
          ((Finset.card_filter_le (Finset.univ : Finset (Fin k))
            (fun j ↦ b j = true)).trans_eq (Fintype.card_fin k)))⟩ := by
  intro m
  have hcons (b₀ : Bool) : Fin.cons (planeBasisForm b₀) (fun j : Fin k ↦ planeBasisForm (b j)) =
      fun j : Fin (k + 1) ↦ planeBasisForm (Fin.cons (α := fun _ ↦ Bool) b₀ b j) := by
    ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
  have hcnt (b₀ : Bool) :
      (Finset.univ.filter (fun j : Fin (k + 1) ↦
          Fin.cons (α := fun _ ↦ Bool) b₀ b j = true)).card =
        (if b₀ = true then 1 else 0) + m := by
    simp only [m, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [d_eval_coord, ← planeBasisForm_false, ← planeBasisForm_true, hcons false, hcons true,
    evalForms_planeSymmTensor_basis, evalForms_planeSymmTensor_basis]
  congr 2
  · exact congrArg c (Fin.ext (by simpa using hcnt false))
  · exact congrArg c (Fin.ext (by simp [hcnt true, Nat.add_comm]))

end PlaneBasis

end Papers.arxiv_2607_17407
