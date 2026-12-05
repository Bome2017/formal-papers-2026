module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.LiftedCNF
public import Papers.lipics_itcs_2026_81.Closure
public import Papers.lipics_itcs_2026_81.AmortizedClosure
public import Mathlib.Basic.Real.Basic

/-!
# Linear Solution Probability Bounds (`Lemma 12`) and Stifling Gadgets (`Lemma 13`)

This module formalizes Sections 2.4 (end) and 2.5 of `lipics-itcs-2026-81`:
* **Lemma 12** (`lemma12_solution_prob_le_nat`, `lemma12_solution_prob_le`): upper bound
  `Pr[τ satisfies Ψ] ≤ 2^{|tildeCl(L(Φ))| - |tildeCl(L(Ψ))|}` on solutions of `Φ` agreeing
  with a partial assignment on `Cl(L(Φ))`, plus its unlifted-fiber extension.
* **Safe-basis solution parametrization** (`exists_solution_extending_nonpivots`,
  `safe_solution_equiv`): any satisfiable linear system admits solutions extending arbitrary values
  on non-pivot coordinates outside `Cl(L(Ψ))`.
* **Stifling gadgets** (`IsKStifling`, `maj5_is_two_stifling`) and **Lemma 13**
  (`lemma13_satisfiable_lift`): compatibility of lifted clauses `φ ∘ g` with `1`-stifling gadgets.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Linear Form Evaluation Algebra -/

section EvalAlgebra

variable {V : Type*}

@[simp] theorem LinearForm.eval_add_assign (f : LinearForm V) (σ τ : V → ZMod 2) :
    f.eval (σ + τ) = f.eval σ + f.eval τ := by
  classical
  simp only [LinearForm.eval_eq_sum, Pi.add_apply, mul_add]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finset.sum_add_distrib]

@[simp] theorem LinearForm.eval_neg_assign (f : LinearForm V) (σ : V → ZMod 2) :
    f.eval (-σ) = -f.eval σ := by
  simp only [LinearForm.eval_eq_sum, Pi.neg_apply, mul_neg]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_neg_distrib]

@[simp] theorem LinearForm.eval_sub_assign (f : LinearForm V) (σ τ : V → ZMod 2) :
    f.eval (σ - τ) = f.eval σ - f.eval τ := by
  rw [sub_eq_add_neg, LinearForm.eval_add_assign, LinearForm.eval_neg_assign, ← sub_eq_add_neg]

theorem LinearSystem.eval_eq_true_iff_sub {Φ : LinearSystem V} {σ₀ σ : V → ZMod 2}
    (hσ₀ : Φ.eval σ₀ = true) :
    Φ.eval σ = true ↔ ∀ f ∈ Φ.formSet, f.eval (σ - σ₀) = 0 := by
  rw [LinearSystem.eval_eq_true_iff] at hσ₀ ⊢
  constructor
  · rintro h f ⟨e, he, rfl⟩
    rw [LinearForm.eval_sub_assign, h e he, hσ₀ e he, sub_self]
  · intro h e he
    have hz : e.form.eval (σ - σ₀) = 0 := h e.form ⟨e, he, rfl⟩
    rw [LinearForm.eval_sub_assign, sub_eq_zero] at hz
    rw [hz, hσ₀ e he]

theorem LinearSystem.eval_add_of_zero {Φ : LinearSystem V} {σ₀ δ : V → ZMod 2}
    (hσ₀ : Φ.eval σ₀ = true) (hδ : ∀ f ∈ Φ.formSet, f.eval δ = 0) :
    Φ.eval (σ₀ + δ) = true := by
  rw [LinearSystem.eval_eq_true_iff_sub hσ₀, add_sub_cancel_left]
  exact hδ

end EvalAlgebra

/-! ### Solution Space Parametrization via Safe Bases and Lemma 12 -/

section Lemma12AndSafeBasis

variable {V : Type*} {ℓ : ℕ}

/-- Linear map evaluating every linear form in `span F` on an assignment `δ`. -/
@[expose] noncomputable def evalDual (F : Set (LinearForm (V × Fin ℓ))) :
    (V × Fin ℓ → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F) where
  toFun δ :=
    { toFun := fun f => f.1.eval δ
      map_add' := fun f g => LinearForm.eval_add f.1 g.1 δ
      map_smul' := fun c f => LinearForm.eval_smul c f.1 δ }
  map_add' δ₁ δ₂ := by ext f; exact LinearForm.eval_add_assign f.1 δ₁ δ₂
  map_smul' c δ := by
    ext f
    change f.1.eval (c • δ) = c * f.1.eval δ
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]
      simp [LinearForm.eval_eq_sum]
    · have hc1 : c = 1 := by
        fin_cases c
        · exact absurd rfl hc
        · rfl
      subst hc1
      simp

@[simp] theorem evalDual_piSingle [DecidableEq V] (F : Set (LinearForm (V × Fin ℓ)))
    (x : V × Fin ℓ) :
    evalDual F (Pi.single x (1 : ZMod 2)) = colVec F x := by
  ext f
  simp only [evalDual, colVec_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearForm.eval_eq_sum]
  have hpt : ∀ v : V × Fin ℓ, f.1 v * (Pi.single x (1 : ZMod 2) : V × Fin ℓ → ZMod 2) v =
      if v = x then f.1 v else 0 := fun v => by
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx]
  rw [Finsupp.sum, Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hx).symm

/-- Subspace of `V × Fin ℓ → ZMod 2` consisting of assignments vanishing on `S × Fin ℓ`. -/
@[expose] def vanishingSub (V : Type*) (ℓ : ℕ) (S : Finset V) :
    Submodule (ZMod 2) (V × Fin ℓ → ZMod 2) where
  carrier := { δ | ∀ i ∈ S, ∀ j : Fin ℓ, δ (i, j) = 0 }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun h₁ h₂ i hi j => by simp [h₁ i hi j, h₂ i hi j]
  smul_mem' := fun c _ h i hi j => by simp [h i hi j]

theorem evalDual_mem_ker_iff (F : Set (LinearForm (V × Fin ℓ))) (δ : V × Fin ℓ → ZMod 2) :
    evalDual F δ = 0 ↔ ∀ f ∈ F, f.eval δ = 0 := by
  constructor
  · intro h f hf
    have := congrArg (fun φ : Module.Dual (ZMod 2) (Submodule.span (ZMod 2) F) =>
      φ ⟨f, Submodule.subset_span hf⟩) h
    simpa [evalDual] using this
  · intro h
    ext ⟨f, hf⟩
    induction hf using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simp [evalDual]
    | add f g _ _ ihf ihg =>
      simp only [evalDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at ihf ihg ⊢
      rw [LinearForm.eval_add, ihf, ihg, add_zero]
    | smul c f _ ih =>
      simp only [evalDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at ih ⊢
      rw [LinearForm.eval_smul, ih, mul_zero]

variable [Fintype V] [DecidableEq V]

theorem evalDual_range_vanishingSub (F : Set (LinearForm (V × Fin ℓ))) (S : Finset V) :
    LinearMap.range ((evalDual F).domRestrict (vanishingSub V ℓ S)) =
      (Finset.univ \ S).sup (blockSpan F) := by
  apply le_antisymm
  · rintro _ ⟨⟨δ, hδ⟩, rfl⟩
    have hsum :
        δ = ∑ i ∈ Finset.univ \ S, ∑ j : Fin ℓ, δ (i, j) • Pi.single (i, j) (1 : ZMod 2) := by
      ext ⟨i, j⟩
      simp only [Finset.sum_apply]
      by_cases hiS : i ∈ S
      · rw [hδ i hiS j]
        symm
        refine Finset.sum_eq_zero fun i' hi' => ?_
        have hine : i' ≠ i := fun h => (Finset.mem_sdiff.1 hi').2 (h ▸ hiS)
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_of_ne (fun h => hine (congrArg Prod.fst h).symm), mul_zero]
      · have hiI : i ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiS⟩
        symm
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [Pi.single_eq_of_ne (fun h => hj' (congrArg Prod.snd h).symm), mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [Pi.single_eq_of_ne (fun h => hi' (congrArg Prod.fst h).symm), mul_zero]
        · intro hi; exact absurd hiI hi
    change evalDual F δ ∈ (Finset.univ \ S).sup (blockSpan F)
    nth_rw 1 [hsum]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, evalDual_piSingle]
    exact Finset.le_sup (f := blockSpan F) hi (Submodule.smul_mem _ _ (colVec_mem_blockSpan F i j))
  · rw [Finset.sup_le_iff]
    intro i hi
    rw [blockSpan_eq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hiS : i ∉ S := (Finset.mem_sdiff.1 hi).2
    refine ⟨⟨Pi.single (i, j) 1, ?_⟩, evalDual_piSingle F (i, j)⟩
    intro i' hi' j'
    refine Pi.single_eq_of_ne (fun h => hiS ?_) _
    have h1 : i' = i := congrArg Prod.fst h
    exact h1 ▸ hi'

private theorem vanishingSub_finrank (S : Finset V) :
    Module.finrank (ZMod 2) ↥(vanishingSub V ℓ S) = (Finset.univ \ S).card * ℓ := by
  let I := Finset.univ \ S
  let e : ↥(vanishingSub V ℓ S) ≃ₗ[ZMod 2] (I × Fin ℓ → ZMod 2) :=
    { toFun := fun δ x => δ.1 (x.1.1, x.2)
      invFun := fun f =>
        ⟨fun x => if hx : x.1 ∈ I then f (⟨x.1, hx⟩, x.2) else 0, fun i hi j => by
          have hnot : i ∉ I := fun h => (Finset.mem_sdiff.1 h).2 hi
          exact dite_eq_right hnot⟩
      left_inv := fun δ => by
        ext ⟨i, j⟩
        by_cases hi : i ∈ I
        · simp [hi]
        · have hiS : i ∈ S := by
            by_contra hns
            exact hi (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hns⟩)
          simp [hi, δ.2 i hiS j]
      right_inv := fun f => by
        ext ⟨⟨i, hi⟩, j⟩
        simp [hi]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

/-- Exact affine-subspace formula for `{ σ // Φ.eval σ = true ∧ σ agrees with π on S }`. -/
theorem card_solutions_agreeing_eq_two_pow (F : Set (LinearForm (V × Fin ℓ))) (S : Finset V) :
    ∃ d : ℕ, d + Module.finrank (ZMod 2) ↥((Finset.univ \ S).sup (blockSpan F)) =
        (Finset.univ \ S).card * ℓ ∧
      Nat.card { δ : V × Fin ℓ → ZMod 2 //
        (∀ f ∈ F, f.eval δ = 0) ∧ (∀ i ∈ S, ∀ j : Fin ℓ, δ (i, j) = 0) } = 2 ^ d := by
  let K := LinearMap.ker ((evalDual F).domRestrict (vanishingSub V ℓ S))
  have hrk :=
    LinearMap.finrank_range_add_finrank_ker ((evalDual F).domRestrict (vanishingSub V ℓ S))
  rw [evalDual_range_vanishingSub F S, vanishingSub_finrank S] at hrk
  let e : { δ : V × Fin ℓ → ZMod 2 //
      (∀ f ∈ F, f.eval δ = 0) ∧ (∀ i ∈ S, ∀ j : Fin ℓ, δ (i, j) = 0) } ≃ K :=
    { toFun := fun δ =>
        ⟨⟨δ.1, δ.2.2⟩, by
          change evalDual F δ.1 = 0
          exact (evalDual_mem_ker_iff F δ.1).2 δ.2.1⟩
      invFun := fun k =>
        ⟨k.1.1, (evalDual_mem_ker_iff F k.1.1).1 k.2, k.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Module.finrank (ZMod 2) K, by rw [add_comm]; exact hrk, ?_⟩
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, submodule_card_eq_two_pow]

/-- **Lemma 12 (natural-number form)**: if `Φ, Ψ` are linear systems over `V × Fin ℓ`,
`π` fixes lifted variables on `Cl(L(Φ)) × Fin ℓ`, and `Σ` is the set of extensions solving `Φ`,
then `2 ^ |tildeCl(L(Ψ))| * |Σ ∩ Sol(Ψ)| ≤ 2 ^ |tildeCl(L(Φ))| * |Σ|`. -/
theorem lemma12_solution_prob_le_nat [LinearOrder V] (Φ Ψ : LinearSystem (V × Fin ℓ))
    (π : closure Φ.formSet → Fin ℓ → ZMod 2) :
    let F := Φ.formSet
    let G := Ψ.formSet
    let S := closure F
    let Sigma : Finset (V × Fin ℓ → ZMod 2) :=
      Finset.univ.filter fun σ => Φ.eval σ = true ∧ ∀ i : S, ∀ j, σ (i.1, j) = π i j
    2 ^ (amortizedClosure G).card * (Sigma.filter fun σ => Ψ.eval σ = true).card ≤
      2 ^ (amortizedClosure F).card * Sigma.card := by
  classical
  intro F G S Sigma
  let SigmaPsi := Sigma.filter fun σ => Ψ.eval σ = true
  by_cases hne : SigmaPsi.Nonempty
  · obtain ⟨σ₀, hσ₀_mem⟩ := hne
    have hσ₀_Sig : σ₀ ∈ Sigma := (Finset.mem_filter.1 hσ₀_mem).1
    have hσ₀_Phi : Φ.eval σ₀ = true := (Finset.mem_filter.1 hσ₀_Sig).2.1
    have hσ₀_pi : ∀ i : S, ∀ j, σ₀ (i.1, j) = π i j := (Finset.mem_filter.1 hσ₀_Sig).2.2
    have hσ₀_Psi : Ψ.eval σ₀ = true := (Finset.mem_filter.1 hσ₀_mem).2
    have heq_Sig : Sigma.card = Nat.card { δ : V × Fin ℓ → ZMod 2 //
        (∀ f ∈ F, f.eval δ = 0) ∧ (∀ i ∈ S, ∀ j : Fin ℓ, δ (i, j) = 0) } := by
      rw [← Fintype.card_coe Sigma, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun σ => ⟨σ.1 - σ₀, ?_, ?_⟩
          invFun := fun δ => ⟨σ₀ + δ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          left_inv := fun σ => Subtype.ext (by ext x; simp)
          right_inv := fun δ => Subtype.ext (by ext x; simp) }
      · exact (LinearSystem.eval_eq_true_iff_sub hσ₀_Phi).1 (Finset.mem_filter.1 σ.2).2.1
      · intro i hi j
        simp [(Finset.mem_filter.1 σ.2).2.2 ⟨i, hi⟩ j, hσ₀_pi ⟨i, hi⟩ j]
      · exact LinearSystem.eval_add_of_zero hσ₀_Phi δ.2.1
      · intro i j
        simp [δ.2.2 i.1 i.2 j, hσ₀_pi i j]
    have heq_Psi : SigmaPsi.card = Nat.card { δ : V × Fin ℓ → ZMod 2 //
        (∀ f ∈ F ∪ G, f.eval δ = 0) ∧ (∀ i ∈ S, ∀ j : Fin ℓ, δ (i, j) = 0) } := by
      rw [← Fintype.card_coe SigmaPsi, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun σ => ⟨σ.1 - σ₀, ?_, ?_⟩
          invFun := fun δ => ⟨σ₀ + δ.1, Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩⟩
          left_inv := fun σ => Subtype.ext (by ext x; simp)
          right_inv := fun δ => Subtype.ext (by ext x; simp) }
      · have hs := Finset.mem_filter.1 σ.2
        rintro f (hfF | hfG)
        · exact (LinearSystem.eval_eq_true_iff_sub hσ₀_Phi).1 (Finset.mem_filter.1 hs.1).2.1 f hfF
        · exact (LinearSystem.eval_eq_true_iff_sub hσ₀_Psi).1 hs.2 f hfG
      · intro i hi j
        have hs := (Finset.mem_filter.1 (Finset.mem_filter.1 σ.2).1).2.2
        simp [hs ⟨i, hi⟩ j, hσ₀_pi ⟨i, hi⟩ j]
      · exact LinearSystem.eval_add_of_zero hσ₀_Phi fun f hf => δ.2.1 f (Or.inl hf)
      · intro i j
        simp [δ.2.2 i.1 i.2 j, hσ₀_pi i j]
      · exact LinearSystem.eval_add_of_zero hσ₀_Psi fun f hf => δ.2.1 f (Or.inr hf)
    obtain ⟨d_F, hdF_sum, hcard_F⟩ := card_solutions_agreeing_eq_two_pow F S
    obtain ⟨d_FG, hdFG_sum, hcard_FG⟩ := card_solutions_agreeing_eq_two_pow (F ∪ G) S
    let I := Finset.univ \ S
    obtain ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span, hcov_AS⟩ :=
      safe_basis_union_closure_isCoverable F
    have hA_I_card : A_I.card = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
      calc A_I.card = Fintype.card A_I := (Fintype.card_coe _).symm
        _ = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2)
              (Set.range fun a : A_I => colVec F (a.1, j_I a))) :=
            (finrank_span_eq_card hA_I_ind).symm
        _ = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
            congrArg (fun M : Submodule (ZMod 2) _ => Module.finrank (ZMod 2) ↥M) hA_I_span
    have hdisj_AS : Disjoint A_I S := Finset.disjoint_left.2 fun a haI haS =>
      (Finset.mem_sdiff.1 (hA_I_sub haI)).2 haS
    have hAS_le_clF : A_I.card + S.card ≤ (amortizedClosure F).card := by
      rw [← Finset.card_union_of_disjoint hdisj_AS]
      exact isCoverable_card_le_amortizedClosure hcov_AS
    let B_G := amortizedClosure G
    have hcov_BG : IsCoverable (F ∪ G) B_G :=
      (amortizedClosure_isCoverable G).of_span_le (Submodule.span_mono Set.subset_union_right)
    have hBG_I_sub : B_G \ S ⊆ I := fun y hy =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hy).2⟩
    have hBG_I_card : (B_G \ S).card ≤ Module.finrank (ZMod 2) ↥(I.sup (blockSpan (F ∪ G))) :=
      ((hcov_BG.mono Finset.sdiff_subset).rado (B_G \ S) Finset.Subset.rfl).trans
        (Submodule.finrank_mono (Finset.sup_mono hBG_I_sub))
    have hBG_split : B_G.card ≤ (B_G \ S).card + S.card := by
      have h1 : B_G.card = (B_G ∩ S).card + (B_G \ S).card :=
        (Finset.card_inter_add_card_sdiff B_G S).symm
      have h2 : (B_G ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hexp_le : B_G.card + d_FG ≤ (amortizedClosure F).card + d_F := by
      dsimp only [I] at hA_I_card hBG_I_card
      omega
    have hpow_le : 2 ^ ((amortizedClosure G).card + d_FG) ≤
        2 ^ ((amortizedClosure F).card + d_F) :=
      Nat.pow_le_pow_right (by decide) hexp_le
    rw [heq_Sig, hcard_F, heq_Psi, hcard_FG]
    change 2 ^ (amortizedClosure G).card * 2 ^ d_FG ≤ 2 ^ (amortizedClosure F).card * 2 ^ d_F
    rwa [← pow_add, ← pow_add]
  · have h0 : SigmaPsi.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
    change 2 ^ (amortizedClosure G).card * SigmaPsi.card ≤
      2 ^ (amortizedClosure F).card * Sigma.card
    rw [h0, mul_zero]
    exact Nat.zero_le _

/-- **Lemma 12 (real-valued probability form)**: for nonempty `Σ`,
`(Σ ∩ Sol(Ψ)).card / Σ.card ≤ 2 ^ |tildeCl(L(Φ))| / 2 ^ |tildeCl(L(Ψ))|`. -/
theorem lemma12_solution_prob_le [LinearOrder V] (Φ Ψ : LinearSystem (V × Fin ℓ))
    (π : closure Φ.formSet → Fin ℓ → ZMod 2) :
    let F := Φ.formSet
    let G := Ψ.formSet
    let S := closure F
    let Sigma : Finset (V × Fin ℓ → ZMod 2) :=
      Finset.univ.filter fun σ => Φ.eval σ = true ∧ ∀ i : S, ∀ j, σ (i.1, j) = π i j
    Sigma.Nonempty →
      ((Sigma.filter fun σ => Ψ.eval σ = true).card : ℝ) / Sigma.card ≤
        (2 : ℝ) ^ (amortizedClosure F).card / (2 : ℝ) ^ (amortizedClosure G).card := by
  intro F G S Sigma hne
  have hnat := lemma12_solution_prob_le_nat Φ Ψ π
  dsimp only at hnat
  have hreal : ((2 : ℝ) ^ (amortizedClosure G).card) *
      ((Sigma.filter fun σ => Ψ.eval σ = true).card : ℝ) ≤
      ((2 : ℝ) ^ (amortizedClosure F).card) * (Sigma.card : ℝ) := by
    exact_mod_cast hnat
  have hposSig : (0 : ℝ) < Sigma.card := Nat.cast_pos.2 hne.card_pos
  have hposPow : (0 : ℝ) < (2 : ℝ) ^ (amortizedClosure G).card := pow_pos (by norm_num) _
  rw [div_le_div_iff₀ hposSig hposPow]
  linarith

/-- **Lemma 12 (unlifted-fiber union extension)**: partitioning any set of solutions of `Φ` whose
projection onto `Cl(L(Φ)) × Fin ℓ` satisfies `P` into fibers `Σ_π` preserves the exact
`2 ^ |tildeCl(L(Φ))| - |tildeCl(L(Ψ))|` bound. -/
theorem lemma12_unlifted_fiber_prob_le_nat [LinearOrder V] (Φ Ψ : LinearSystem (V × Fin ℓ))
    (P : (closure Φ.formSet → Fin ℓ → ZMod 2) → Prop) [DecidablePred P] :
    let F := Φ.formSet
    let G := Ψ.formSet
    let SigmaP : Finset (V × Fin ℓ → ZMod 2) :=
      Finset.univ.filter fun σ => Φ.eval σ = true ∧ P (fun i j => σ (i.1, j))
    2 ^ (amortizedClosure G).card * (SigmaP.filter fun σ => Ψ.eval σ = true).card ≤
      2 ^ (amortizedClosure F).card * SigmaP.card := by
  classical
  intro F G SigmaP
  let proj : (V × Fin ℓ → ZMod 2) → (closure F → Fin ℓ → ZMod 2) := fun σ i j => σ (i.1, j)
  let fibers : Finset (closure F → Fin ℓ → ZMod 2) := Finset.univ.filter P
  have hSig_part : SigmaP.card = ∑ π ∈ fibers,
      (Finset.univ.filter fun σ : V × Fin ℓ → ZMod 2 =>
        Φ.eval σ = true ∧ ∀ i : closure F, ∀ j, σ (i.1, j) = π i j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := fibers)]
    · refine Finset.sum_congr rfl fun π hπ => congrArg Finset.card ?_
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SigmaP, proj]
      constructor
      · rintro ⟨⟨hPhi, _⟩, hproj⟩
        exact ⟨hPhi, fun i j => by rw [← hproj]⟩
      · rintro ⟨hPhi, hall⟩
        have hproj : proj σ = π := funext fun i => funext fun j => hall i j
        exact ⟨⟨hPhi, by
          change P (proj σ)
          rw [hproj]
          exact (Finset.mem_filter.1 hπ).2⟩, hproj⟩
    · intro σ hσ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hσ).2.2⟩
  have hPsi_part : (SigmaP.filter fun σ => Ψ.eval σ = true).card = ∑ π ∈ fibers,
      ((Finset.univ.filter fun σ : V × Fin ℓ → ZMod 2 =>
        Φ.eval σ = true ∧ ∀ i : closure F, ∀ j, σ (i.1, j) = π i j).filter
        fun σ => Ψ.eval σ = true).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := fibers)]
    · refine Finset.sum_congr rfl fun π hπ => congrArg Finset.card ?_
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SigmaP, proj]
      constructor
      · rintro ⟨⟨⟨hPhi, _⟩, hPsi⟩, hproj⟩
        exact ⟨⟨hPhi, fun i j => by rw [← hproj]⟩, hPsi⟩
      · rintro ⟨⟨hPhi, hall⟩, hPsi⟩
        have hproj : proj σ = π := funext fun i => funext fun j => hall i j
        exact ⟨⟨⟨hPhi, by
          change P (proj σ)
          rw [hproj]
          exact (Finset.mem_filter.1 hπ).2⟩, hPsi⟩, hproj⟩
    · intro σ hσ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2.2⟩
  rw [hPsi_part, hSig_part, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ => lemma12_solution_prob_le_nat Φ Ψ π

/-- **Safe-basis solution extension**: given any solution `σ₀` of linear system `Φ` on
`V × Fin ℓ`, using `isSafe_compl_closure Φ.formSet` we obtain at most one pivot coordinate `j_I a`
for each `a ∈ A_I ⊆ univ \ Cl(L(Φ))` such that ANY target assignment on non-pivot coordinates
outside `Cl(L(Φ))` can be realized by a solution `σ` of `Φ` agreeing with `σ₀` on `Cl(L(Φ))`. -/
theorem exists_solution_extending_nonpivots (Φ : LinearSystem (V × Fin ℓ))
    {σ₀ : V × Fin ℓ → ZMod 2} (hσ₀ : Φ.eval σ₀ = true) :
    ∃ (A_I : Finset V) (_ : A_I ⊆ Finset.univ \ closure Φ.formSet) (j_I : A_I → Fin ℓ),
      ∀ target : (V × Fin ℓ) → ZMod 2,
        ∃ σ : V × Fin ℓ → ZMod 2,
          Φ.eval σ = true ∧
          (∀ i ∈ closure Φ.formSet, ∀ j : Fin ℓ, σ (i, j) = σ₀ (i, j)) ∧
          (∀ (i : V) (j : Fin ℓ), i ∉ closure Φ.formSet →
            (∀ hi : i ∈ A_I, j ≠ j_I ⟨i, hi⟩) → σ (i, j) = target (i, j)) := by
  classical
  let F := Φ.formSet
  let S := closure F
  let I := Finset.univ \ S
  obtain ⟨A_I, hA_I_sub, j_I, _, hA_I_span⟩ := isSafe_compl_closure F
  refine ⟨A_I, hA_I_sub, j_I, fun target => ?_⟩
  let isPivot : V × Fin ℓ → Prop := fun x => ∃ hx : x.1 ∈ A_I, x.2 = j_I ⟨x.1, hx⟩
  let δ_free : V × Fin ℓ → ZMod 2 := fun x =>
    if x.1 ∈ S ∨ isPivot x then 0 else target x - σ₀ x
  have hδ_free_van : δ_free ∈ vanishingSub V ℓ S := fun i hi j => by
    have hiS : i ∈ S := hi
    dsimp only [δ_free]
    split_ifs with h
    · rfl
    · exact absurd (Or.inl hiS) h
  have hmem_range : evalDual F δ_free ∈ I.sup (blockSpan F) := by
    rw [← evalDual_range_vanishingSub F S]
    exact ⟨⟨δ_free, hδ_free_van⟩, rfl⟩
  rw [← hA_I_span, Finsupp.mem_span_iff_linearCombination] at hmem_range
  obtain ⟨c, hc⟩ := hmem_range
  have hpre : ∀ x : ↑(Set.range fun a : A_I => colVec F (a.1, j_I a)),
      ∃ a : A_I, colVec F (a.1, j_I a) = x.1 := fun x => x.2
  choose a_of ha_of using hpre
  let δ_piv : V × Fin ℓ → ZMod 2 :=
    ∑ x ∈ c.support, c x • Pi.single ((a_of x).1, j_I (a_of x)) (1 : ZMod 2)
  have hdual_piv : evalDual F δ_piv = evalDual F δ_free := by
    rw [← hc]
    dsimp only [δ_piv, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, evalDual_piSingle, ha_of x]
  let δ := δ_free - δ_piv
  have hδ_ker : ∀ f ∈ F, f.eval δ = 0 := by
    rw [← evalDual_mem_ker_iff F δ]
    change evalDual F (δ_free - δ_piv) = 0
    rw [map_sub, hdual_piv, sub_self]
  refine ⟨σ₀ + δ, LinearSystem.eval_add_of_zero hσ₀ hδ_ker, ?_, ?_⟩
  · intro i hi j
    have hiA : i ∉ A_I := fun ha => (Finset.mem_sdiff.1 (hA_I_sub ha)).2 hi
    have hfree0 : δ_free (i, j) = 0 := by
      have hiS : i ∈ S := hi
      dsimp only [δ_free]
      split_ifs with h
      · rfl
      · exact absurd (Or.inl hiS) h
    have hpiv0 : δ_piv (i, j) = 0 := by
      dsimp only [δ_piv]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ((a_of x).1, j_I (a_of x)) ≠ (i, j) := fun h => by
        have h1 : (a_of x).1 = i := congrArg Prod.fst h
        exact hiA (h1 ▸ (a_of x).2)
      simp [Pi.single_eq_of_ne hne.symm]
    simp [δ, hfree0, hpiv0]
  · intro i j hiS hnotpiv
    have hnp : ¬ isPivot (i, j) := fun ⟨hiA, hj⟩ => hnotpiv hiA hj
    have hfree_eq : δ_free (i, j) = target (i, j) - σ₀ (i, j) := by
      have hniS : i ∉ S := hiS
      dsimp only [δ_free]
      split_ifs with h
      · exact absurd h (not_or.2 ⟨hniS, hnp⟩)
      · rfl
    have hpiv0 : δ_piv (i, j) = 0 := by
      dsimp only [δ_piv]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : ((a_of x).1, j_I (a_of x)) ≠ (i, j) := fun h => by
        have h1 : (a_of x).1 = i := congrArg Prod.fst h
        have h2 : j_I (a_of x) = j := congrArg Prod.snd h
        apply hnp
        have hiA : i ∈ A_I := h1 ▸ (a_of x).2
        refine ⟨hiA, ?_⟩
        have haeq : a_of x = ⟨i, hiA⟩ := Subtype.ext h1
        rw [← h2, haeq]
      simp [Pi.single_eq_of_ne hne.symm]
    have hδeq : δ (i, j) = target (i, j) - σ₀ (i, j) := by simp [δ, hfree_eq, hpiv0]
    simp only [Pi.add_apply, hδeq]
    ring

/-- **Affine basis equivalence**: for any `σ₀` solving `Φ`, fixing the `≤ 1` pivot per block
outside `Cl(L(Φ))` determines a linear equivalence from the free coordinates to solutions of `Φ`
agreeing with `σ₀` on `Cl(L(Φ))`. -/
theorem safe_solution_equiv (Φ : LinearSystem (V × Fin ℓ))
    {σ₀ : V × Fin ℓ → ZMod 2} (hσ₀ : Φ.eval σ₀ = true) :
    ∃ (A_I : Finset V) (_ : A_I ⊆ Finset.univ \ closure Φ.formSet) (j_I : A_I → Fin ℓ),
      let Pivots : Finset (V × Fin ℓ) := A_I.attach.image fun a => (a.1, j_I a)
      let Free := ((Finset.univ \ closure Φ.formSet) ×ˢ (Finset.univ : Finset (Fin ℓ))) \ Pivots
      Nonempty ((Free → ZMod 2) ≃
        { σ : V × Fin ℓ → ZMod 2 //
          Φ.eval σ = true ∧ ∀ i ∈ closure Φ.formSet, ∀ j : Fin ℓ, σ (i, j) = σ₀ (i, j) }) := by
  classical
  let F := Φ.formSet
  let S := closure F
  let I := Finset.univ \ S
  obtain ⟨A_I, hA_I_sub, j_I, hA_I_ind, hA_I_span⟩ := isSafe_compl_closure F
  let Pivots : Finset (V × Fin ℓ) := A_I.attach.image fun a => (a.1, j_I a)
  let Free := (I ×ˢ (Finset.univ : Finset (Fin ℓ))) \ Pivots
  have hPiv_sub : Pivots ⊆ I ×ˢ (Finset.univ : Finset (Fin ℓ)) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_product.2 ⟨hA_I_sub a.2, Finset.mem_univ _⟩
  have hFree_card : Fintype.card Free = I.card * ℓ - A_I.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hPiv_sub, Finset.card_product,
      Finset.card_univ,
      Fintype.card_fin]
    have hPiv_card : Pivots.card = A_I.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        exact Subtype.ext (congrArg Prod.fst h)), Finset.card_attach]
    rw [hPiv_card]
  obtain ⟨d, hd_sum, hcard_sol⟩ := card_solutions_agreeing_eq_two_pow F S
  have hA_I_card : A_I.card = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
    calc A_I.card = Fintype.card A_I := (Fintype.card_coe _).symm
      _ = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2)
            (Set.range fun a : A_I => colVec F (a.1, j_I a))) :=
          (finrank_span_eq_card hA_I_ind).symm
      _ = Module.finrank (ZMod 2) ↥(I.sup (blockSpan F)) :=
          congrArg (fun M : Submodule (ZMod 2) _ => Module.finrank (ZMod 2) ↥M) hA_I_span
  let Sol := { σ : V × Fin ℓ → ZMod 2 //
    Φ.eval σ = true ∧ ∀ i ∈ S, ∀ j : Fin ℓ, σ (i, j) = σ₀ (i, j) }
  have hSol_card : Fintype.card Sol = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hcard_sol]
    refine Nat.card_congr
      { toFun := fun σ => ⟨σ.1 - σ₀, (LinearSystem.eval_eq_true_iff_sub hσ₀).1 σ.2.1,
          fun i hi j => by simp [σ.2.2 i hi j]⟩
        invFun := fun δ => ⟨σ₀ + δ.1, LinearSystem.eval_add_of_zero hσ₀ δ.2.1,
          fun i hi j => by simp [δ.2.2 i hi j]⟩
        left_inv := fun σ => Subtype.ext (by ext x; simp)
        right_inv := fun δ => Subtype.ext (by ext x; simp) }
  have hcard_eq : Fintype.card (Free → ZMod 2) = Fintype.card Sol := by
    rw [Fintype.card_fun, ZMod.card, hFree_card, hSol_card]
    congr 1
    dsimp only [I] at hd_sum hA_I_card ⊢
    omega
  exact ⟨A_I, hA_I_sub, j_I, ⟨Fintype.equivOfCardEq hcard_eq⟩⟩

end Lemma12AndSafeBasis

/-! ### Block-Respectful Assignments, Stifling Gadgets, and Lemma 13 -/

section StiflingSection

variable {V : Type*} {ℓ : ℕ}

/-- A partial assignment `ρ : (V × Fin ℓ) → Option Bool` is **block-respectful** if for every
block `v : V`, `ρ` assigns all `ℓ` coordinates of block `v` or none of them. -/
@[expose] def blockRespectful (ρ : (V × Fin ℓ) → Option Bool) : Prop :=
  ∀ v : V, (∀ j : Fin ℓ, (ρ (v, j)).isSome) ∨ (∀ j : Fin ℓ, ρ (v, j) = none)

/-- Induced unlifted partial assignment `hat ρ` on `V` when `ρ` is block-respectful. -/
@[expose] def inducedPartialAssign (g : (Fin ℓ → Bool) → Bool)
    (ρ : (V × Fin ℓ) → Option Bool) : V → Option Bool :=
  fun v => if h : ∀ j : Fin ℓ, (ρ (v, j)).isSome
    then some (g fun j => (ρ (v, j)).get (h j))
    else none

/-- A gadget `g : (Fin ℓ → Bool) → Bool` is **`k`-stifling** (`k < ℓ`) if for every set `A` of at
most `k` indices and every target bit `c`, there exists `a : Fin ℓ → Bool` such that any tuple `b`
agreeing with `a` outside `A` evaluates to `c`. -/
@[expose] def IsKStifling (g : (Fin ℓ → Bool) → Bool) (k : ℕ) : Prop :=
  k < ℓ ∧ ∀ A : Finset (Fin ℓ), A.card ≤ k → ∀ c : Bool,
    ∃ a : Fin ℓ → Bool, ∀ b : Fin ℓ → Bool, (∀ j, j ∉ A → b j = a j) → g b = c

theorem IsKStifling.mono {g : (Fin ℓ → Bool) → Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hg : IsKStifling g k₂) : IsKStifling g k₁ :=
  ⟨lt_of_le_of_lt hk hg.1, fun A hA => hg.2 A (hA.trans hk)⟩

theorem IsKStifling.of_card_eq {g : (Fin ℓ → Bool) → Bool} {k : ℕ} (hk : k < ℓ)
    (h : ∀ A : Finset (Fin ℓ), A.card = k → ∀ c : Bool,
      ∃ a : Fin ℓ → Bool, ∀ b : Fin ℓ → Bool, (∀ j, j ∉ A → b j = a j) → g b = c) :
    IsKStifling g k := by
  refine ⟨hk, fun A hA c => ?_⟩
  have hex : ∃ A' : Finset (Fin ℓ), A ⊆ A' ∧ A'.card = k := by
    have hcomp : k - A.card ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
    refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun x hxA hxB =>
      (Finset.mem_sdiff.1 (hBsub hxB)).2 hxA
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
    omega
  obtain ⟨A', hAA', hA'card⟩ := hex
  obtain ⟨a, ha⟩ := h A' hA'card c
  exact ⟨a, fun b hb => ha b fun j hj => hb j fun hA => hj (hAA' hA)⟩

/-- `5`-ary majority gadget `Maj₅ : {0,1}⁵ → {0,1}`. -/
@[expose] def maj5 (x : Fin 5 → Bool) : Bool :=
  decide (3 ≤ (Finset.univ.filter fun i => x i = true).card)

/-- `Maj₅` is `2`-stifling (`IsKStifling maj5 2`). -/
theorem maj5_is_two_stifling : IsKStifling maj5 2 := by
  refine ⟨by decide, fun A hA c => ?_⟩
  refine ⟨fun _ => c, fun b hb => ?_⟩
  let S := Finset.univ.filter fun i : Fin 5 => b i = true
  have hcomp_card : 3 ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  cases c
  · have hSsub : S ⊆ A := by
      intro j hj
      by_contra hjA
      have hbf : b j = false := hb j hjA
      have hbt : b j = true := (Finset.mem_filter.1 hj).2
      rw [hbt] at hbf
      cases hbf
    have hScard : S.card ≤ 2 := (Finset.card_le_card hSsub).trans hA
    simp only [maj5]
    exact decide_eq_false (Nat.not_le.2 (Nat.lt_succ_of_le hScard))
  · have hsub : Finset.univ \ A ⊆ S := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hb j (Finset.mem_sdiff.1 hj).2⟩
    have hScard : 3 ≤ S.card := hcomp_card.trans (Finset.card_le_card hsub)
    simp only [maj5]
    exact decide_eq_true hScard

/-- **Lemma 13**: Let `Ψ` be a linear system over `V × Fin ℓ`, and `g` be a `1`-stifling gadget.
Suppose `σ : V × Fin ℓ → Bool` satisfies `Ψ` and `(hat σ)|_{Cl(L(Ψ))}` does not falsify any clause
of `φ`. Then `Ψ` does not contradict any clause `d ∈ φ ∘ g`. -/
theorem lemma13_satisfiable_lift [Fintype V] [DecidableEq V]
    (φ : CNF V) (Ψ : LinearSystem (V × Fin ℓ)) (g : (Fin ℓ → Bool) → Bool)
    (hg : IsKStifling g 1) (σ : (V × Fin ℓ) → Bool)
    (hΨ : Ψ.eval (fun x => boolToZMod2 (σ x)) = true)
    (hnoFalsify : ∀ c ∈ φ, ∃ l ∈ c, l.1 ∈ closure Ψ.formSet → liftAssign g σ l.1 = l.2) :
    ∀ d ∈ cnfLift φ g, ∃ σ' : (V × Fin ℓ) → Bool,
      Ψ.eval (fun x => boolToZMod2 (σ' x)) = true ∧ d.eval σ' = true := by
  classical
  intro d hd
  rw [mem_cnfLift_iff] at hd
  obtain ⟨c, hcφ, hdc⟩ := hd
  obtain ⟨⟨v, b⟩, hvb_mem, hvb_good⟩ := hnoFalsify c hcφ
  have hsat_of_lit : ∀ τ : (V × Fin ℓ) → Bool,
      Literal.eval (liftAssign g τ) (v, b) = true → d.eval τ = true := by
    intro τ hlit
    have hcl_eval : (clauseLift c g).eval τ = true := by
      rw [clauseLift_eval, Clause.eval_eq_true_iff]
      exact ⟨(v, b), hvb_mem, (Literal.eval_eq_true_iff _ _).1 hlit⟩
    exact (CNF.eval_eq_true_iff τ (clauseLift c g)).1 hcl_eval d hdc
  by_cases hvCl : v ∈ closure Ψ.formSet
  · refine ⟨σ, hΨ, hsat_of_lit σ ?_⟩
    exact (Literal.eval_eq_true_iff _ _).2 (hvb_good hvCl)
  · obtain ⟨A_I, _, j_I, hext⟩ :=
      exists_solution_extending_nonpivots Ψ (σ₀ := fun x => boolToZMod2 (σ x)) hΨ
    let A_v : Finset (Fin ℓ) := if h : v ∈ A_I then {j_I ⟨v, h⟩} else ∅
    have hAv_card : A_v.card ≤ 1 := by
      dsimp only [A_v]
      split_ifs <;> simp
    obtain ⟨a, ha⟩ := hg.2 A_v hAv_card b
    let target : (V × Fin ℓ) → ZMod 2 := fun x =>
      if x.1 = v then boolToZMod2 (a x.2) else boolToZMod2 (σ x)
    obtain ⟨σ'_z, hσ'_Ψ, _, hσ'_agree⟩ := hext target
    let σ' : (V × Fin ℓ) → Bool := fun x => zmod2ToBool (σ'_z x)
    have hσ'_bool : (fun x => boolToZMod2 (σ' x)) = σ'_z :=
      funext fun x => boolToZMod2_zmod2ToBool (σ'_z x)
    refine ⟨σ', by rwa [hσ'_bool], hsat_of_lit σ' ?_⟩
    rw [Literal.eval_eq_true_iff, liftAssign_apply]
    refine ha (fun j => σ' (v, j)) fun j hj => ?_
    have hj_np : ∀ hvA : v ∈ A_I, j ≠ j_I ⟨v, hvA⟩ := fun hvA heq => by
      apply hj
      simp [A_v, hvA, heq]
    have heq_z : σ'_z (v, j) = boolToZMod2 (a j) := by
      simpa [target] using hσ'_agree v j hvCl hj_np
    simp [σ', heq_z]

end StiflingSection

end Papers.lipics_itcs_2026_81
