module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.SecondCase.Ordering
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Large Codimension-Four Sunflowers in $k = 2$ Covering Families

This module proves under standard Lean axioms that any $k = 2$ covering family
$\mathcal{F} \subseteq F[X]_{\le D}$ over a finite field $F = \mathbb{F}_q$ whose maximum
codimension-four sunflower has size $r \ge q + 1$ satisfies
$$|\mathcal{F}| \ge q^2 + q.$$

This self-contained partial-circulant duality and subspace sunflower counting bound applies to all
finite fields $F$ without small-$q$ exceptions, ensuring $\frac{|\mathcal{F}| - q^2}{q} \ge 1 \ge
\widetilde{\mathcal{C}}(\lambda) > \widetilde{c}_2$ in the $r \ge q + 1$ branch of the asymptotic
$k = 2$ covering-loss analysis.

## Main declarations

* `Papers.arxiv_2608_18818.card_ge_sq_add_of_q_add_one_le_sunflower`: if a $k = 2$ covering
  family has `Fintype.card F + 1 ≤ maxCodimFourSunflower F D cF`, then
  `Fintype.card F ^ 2 + Fintype.card F ≤ cF.card`.

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

* Section 6.3 (,  for $r \ge q + 1$):
  `card_ge_sq_add_of_q_add_one_le_sunflower`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

section ShiftStructure

private noncomputable def mulXMap (F : Type*) [Field F] : F[X] →ₗ[F] F[X] :=
  LinearMap.mulLeft F Polynomial.X

private lemma mulXMap_apply {F : Type*} [Field F] (p : F[X]) :
    mulXMap F p = Polynomial.X * p := rfl

private lemma mulXMap_injective (F : Type*) [Field F] : Function.Injective (mulXMap F) :=
  mul_right_injective₀ Polynomial.X_ne_zero

private lemma comap_mulXMap_lt_of_pos_finrank {F : Type*} [Field F] {M : ℕ}
    {U : Submodule F F[X]} (hU_deg : U ≤ Polynomial.degreeLT F M)
    (hU_pos : 0 < Module.finrank F U) :
    U ⊓ U.comap (mulXMap F) < U := by
  classical
  refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
  have hle : U ≤ U.comap (mulXMap F) := fun x hx ↦ (heq.symm ▸ hx).2
  have hnt : Nontrivial U := Module.nontrivial_of_finrank_pos hU_pos
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hu₀_ne : u₀.1 ≠ 0 := fun h0 ↦ hu₀ (Subtype.ext h0)
  let degs : Finset ℕ := (Finset.range M).filter fun d ↦ ∃ p ∈ U, p ≠ 0 ∧ p.natDegree = d
  have hdegs_ne : degs.Nonempty := by
    refine ⟨u₀.1.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u₀.1, u₀.2,
      hu₀_ne, rfl⟩⟩
    exact Polynomial.natDegree_lt_iff_degree_lt hu₀_ne |>.mpr
      (Polynomial.mem_degreeLT.mp (hU_deg u₀.2))
  let dmax := degs.max' hdegs_ne
  obtain ⟨_, p, hpU, hp0, hpdeg⟩ := Finset.mem_filter.mp (degs.max'_mem hdegs_ne)
  have hXp_U : Polynomial.X * p ∈ U := hle hpU
  have hXp0 : Polynomial.X * p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hp0
  have hXp_deg : (Polynomial.X * p).natDegree = dmax + 1 := by
    rw [Polynomial.natDegree_X_mul hp0, hpdeg]
  have hXp_mem : dmax + 1 ∈ degs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Polynomial.X * p, hXp_U, hXp0, hXp_deg⟩
    rw [← hXp_deg]
    exact Polynomial.natDegree_lt_iff_degree_lt hXp0 |>.mpr
      (Polynomial.mem_degreeLT.mp (hU_deg hXp_U))
  have hle_max := degs.le_max' (dmax + 1) hXp_mem
  omega

private lemma card_monic_in_submodule_le_of_finrank_le_two {F : Type*} [Field F] [Fintype F]
    {M : ℕ} {U : Submodule F F[X]} (hU_deg : U ≤ Polynomial.degreeLT F M)
    (hdim : Module.finrank F U ≤ 2) {A : Finset F[X]}
    (hA_mon : ∀ f ∈ A, f.Monic) (hA_mem : ∀ f ∈ A, f ∈ U) :
    A.card ≤ Fintype.card F + 1 := by
  classical
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  have hfinU : Finite U := Finite.of_injective
    (fun u : U ↦ (⟨u.1, hU_deg u.2⟩ : Polynomial.degreeLT F M))
    fun u₁ u₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  let _ : Fintype U := Fintype.ofFinite U
  have hU_card : Fintype.card U ≤ Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := U)]
    exact Nat.pow_le_pow_right (by omega) hdim
  have hcard_le : (Finset.univ : Finset (Units F × A)).card ≤
      ((Finset.univ : Finset U).erase 0).card := by
    refine Finset.card_le_card_of_injOn
      (fun cf ↦ (⟨(cf.1 : F) • cf.2.1, U.smul_mem _ (hA_mem cf.2.1 cf.2.2)⟩ : U))
      (fun cf _ ↦ Finset.mem_erase.mpr ⟨fun h0 ↦
        (smul_eq_zero.mp (Subtype.ext_iff.mp h0)).elim cf.1.ne_zero
          (hA_mon cf.2.1 cf.2.2).ne_zero, Finset.mem_univ _⟩) ?_
    rintro ⟨c₁, f₁, hf₁⟩ _ ⟨c₂, f₂, hf₂⟩ _ heq
    have hval : (c₁ : F) • f₁ = (c₂ : F) • f₂ := Subtype.ext_iff.mp heq
    have hlc1 : ((c₁ : F) • f₁).leadingCoeff = (c₁ : F) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (hA_mon f₁ hf₁).leadingCoeff, mul_one]
    have hlc2 : ((c₂ : F) • f₂).leadingCoeff = (c₂ : F) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (hA_mon f₂ hf₂).leadingCoeff, mul_one]
    have hc_u : c₁ = c₂ := Units.ext (by rw [← hlc1, hval, hlc2])
    subst hc_u
    exact Prod.ext rfl (Subtype.ext (smul_right_injective F[X] c₁.ne_zero hval))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : U)), Finset.card_univ] at hcard_le
  have hq2_sub : Fintype.card U - 1 ≤ (Fintype.card F - 1) * (Fintype.card F + 1) := by
    have hmul_id : (Fintype.card F - 1) * (Fintype.card F + 1) + 1 = Fintype.card F ^ 2 := by
      zify [show 1 ≤ Fintype.card F by omega]; ring
    omega
  exact Nat.le_of_mul_le_mul_left (hcard_le.trans hq2_sub) (by omega)

private lemma exists_monic_generator_of_finrank_four {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (hD : 3 ≤ D) {W : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hW_dim : Module.finrank F W = 4) {A : Finset F[X]}
    (hA_mon : ∀ f ∈ A, f.Monic)
    (hA_deg : ∀ f ∈ A, f.natDegree ≤ D)
    (hA_mem : ∀ f ∈ A, circulantBlock F D 2 f ≤ W)
    (hA_card : Fintype.card F + 2 ≤ A.card) :
    ∃ g₀ : F[X], g₀.Monic ∧ g₀.natDegree ≤ D - 2 ∧
      ∀ f : F[X], f.Monic → f.natDegree ≤ D → circulantBlock F D 2 f ≤ W →
        ∃ a ∈ standardMonicFamily F 2, f = g₀ * a := by
  classical
  let W' : Submodule F F[X] := W.map (Polynomial.degreeLT F (D + 2)).subtype
  have hW'_deg : W' ≤ Polynomial.degreeLT F (D + 2) := by
    rintro p ⟨w, _, rfl⟩; exact w.2
  have hW'_dim : Module.finrank F W' = 4 := by
    rw [← (W.equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq, hW_dim]
  let W₀ : Submodule F F[X] := W' ⊓ W'.comap (mulXMap F)
  have hW₀_deg : W₀ ≤ Polynomial.degreeLT F (D + 2) := inf_le_left.trans hW'_deg
  have hblock_in_W₀ : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ D →
      circulantBlock F D 2 f ≤ W → f ∈ W₀ := by
    intro f hf0 hfdeg hfW
    have hf_lt1 : f ∈ Polynomial.degreeLT F (D + 2) := by
      rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hf0]; omega
    have hXf_lt : Polynomial.X * f ∈ Polynomial.degreeLT F (D + 2) := by
      rw [Polynomial.mem_degreeLT,
        ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero Polynomial.X_ne_zero hf0),
        Polynomial.natDegree_X_mul hf0]; omega
    have hf_cb : (⟨f, hf_lt1⟩ : Polynomial.degreeLT F (D + 2)) ∈ circulantBlock F D 2 f := by
      rw [← SetLike.mem_coe, circulantBlock_def]
      exact ⟨1, Polynomial.mem_degreeLT.mpr (by simp), by simp⟩
    have hXf_cb : (⟨Polynomial.X * f, hXf_lt⟩ : Polynomial.degreeLT F (D + 2)) ∈
        circulantBlock F D 2 f := by
      rw [← SetLike.mem_coe, circulantBlock_def]
      refine ⟨Polynomial.X, Polynomial.mem_degreeLT.mpr ?_, mul_comm Polynomial.X f⟩
      rw [Polynomial.degree_X]; exact_mod_cast (by decide : 1 < 2)
    exact ⟨⟨⟨f, hf_lt1⟩, hfW hf_cb, rfl⟩, ⟨⟨Polynomial.X * f, hXf_lt⟩, hfW hXf_cb, rfl⟩⟩
  have hW₀_lt : W₀ < W' := comap_mulXMap_lt_of_pos_finrank hW'_deg (by omega)
  have hW₀_dim_lt : Module.finrank F W₀ < 4 :=
    hW'_dim ▸ Submodule.finrank_lt_finrank_of_lt hW₀_lt
  have hW₀_not_le2 : ¬ Module.finrank F W₀ ≤ 2 := by
    intro hle2
    have hcard := card_monic_in_submodule_le_of_finrank_le_two hW₀_deg hle2 hA_mon
      fun f hf ↦ hblock_in_W₀ f (hA_mon f hf).ne_zero (hA_deg f hf) (hA_mem f hf)
    omega
  have hW₀_dim : Module.finrank F W₀ = 3 := by omega
  let Z : Submodule F F[X] := W₀ ⊓ W₀.comap (mulXMap F)
  have hZ_map : Z.map (mulXMap F) = W₀ ⊓ W₀.map (mulXMap F) := by
    ext q; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, Z]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨hp0, hpX⟩, rfl⟩; exact ⟨hpX, p, hp0, rfl⟩
    · rintro ⟨hq0, p, hp0, rfl⟩; exact ⟨p, ⟨hp0, hq0⟩, rfl⟩
  have hW₀_map_le : W₀.map (mulXMap F) ≤ W' := by
    rintro q ⟨p, hp, rfl⟩; exact hp.2
  have hsup_le : Module.finrank F ↥(W₀ ⊔ W₀.map (mulXMap F)) ≤ 4 := by
    rw [← hW'_dim]; exact Submodule.finrank_mono (sup_le inf_le_left hW₀_map_le)
  have hgrass1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ (W₀.map (mulXMap F))
  have hmap_W₀_dim : Module.finrank F ↥(W₀.map (mulXMap F)) = 3 := by
    rw [← (W₀.equivMapOfInjective (mulXMap F) (mulXMap_injective F)).finrank_eq, hW₀_dim]
  have hZ_dim_ge : 2 ≤ Module.finrank F Z := by
    have hmapZ_dim : Module.finrank F ↥(Z.map (mulXMap F)) = Module.finrank F Z :=
      (Z.equivMapOfInjective (mulXMap F) (mulXMap_injective F)).finrank_eq.symm
    rw [← hmapZ_dim, hZ_map]; omega
  have hZ_lt : Z < W₀ := comap_mulXMap_lt_of_pos_finrank hW₀_deg (by omega)
  have hZ_dim_lt : Module.finrank F Z < 3 :=
    hW₀_dim ▸ Submodule.finrank_lt_finrank_of_lt hZ_lt
  have hZ_dim : Module.finrank F Z = 2 := by omega
  have hZ_map_le : Z.map (mulXMap F) ≤ W₀ := by rintro q ⟨p, hp, rfl⟩; exact hp.2
  have hsup2_le : Module.finrank F ↥(Z ⊔ Z.map (mulXMap F)) ≤ 3 := by
    rw [← hW₀_dim]; exact Submodule.finrank_mono (sup_le inf_le_left hZ_map_le)
  have hgrass2 := Submodule.finrank_sup_add_finrank_inf_eq Z (Z.map (mulXMap F))
  have hmap_Z_dim : Module.finrank F ↥(Z.map (mulXMap F)) = 2 := by
    rw [← (Z.equivMapOfInjective (mulXMap F) (mulXMap_injective F)).finrank_eq, hZ_dim]
  have hinf2_pos : 0 < Module.finrank F ↥(Z ⊓ Z.map (mulXMap F)) := by omega
  have hnt2 : Nontrivial ↥(Z ⊓ Z.map (mulXMap F)) := Module.nontrivial_of_finrank_pos hinf2_pos
  obtain ⟨h_el, hh_ne⟩ := exists_ne (0 : ↥(Z ⊓ Z.map (mulXMap F)))
  obtain ⟨h_in_Z, g, hgZ, hg_eq⟩ := Submodule.mem_inf.mp h_el.2
  have hg_ne : g ≠ 0 := fun hg0 ↦ hh_ne (Subtype.ext (by rw [← hg_eq, hg0, map_zero]; rfl))
  let g₀ : F[X] := toMonic g
  have hg₀_mon : g₀.Monic := monic_toMonic hg_ne
  have hg₀_Z : g₀ ∈ Z := by
    dsimp [g₀]; rw [toMonic_def, ← Polynomial.smul_eq_C_mul]
    exact Z.smul_mem _ hgZ
  have hXg_in_Z : Polynomial.X * g ∈ Z := by
    rw [← mulXMap_apply, hg_eq]; exact h_in_Z
  have hXg₀_Z : Polynomial.X * g₀ ∈ Z := by
    dsimp [g₀]; rw [toMonic_def, mul_left_comm, ← Polynomial.smul_eq_C_mul]
    exact Z.smul_mem _ hXg_in_Z
  have hg₀_W₀ : g₀ ∈ W₀ := hg₀_Z.1
  have hXg₀_W₀ : Polynomial.X * g₀ ∈ W₀ := hXg₀_Z.1
  have hX2g₀_W₀ : Polynomial.X ^ 2 * g₀ ∈ W₀ := by
    have hmem : mulXMap F (Polynomial.X * g₀) ∈ W₀ := hXg₀_Z.2
    rw [mulXMap_apply, ← mul_assoc, ← sq] at hmem
    exact hmem
  have hX3g₀_W' : Polynomial.X ^ 3 * g₀ ∈ W' := by
    have hmem : mulXMap F (Polynomial.X ^ 2 * g₀) ∈ W' := hX2g₀_W₀.2
    rw [mulXMap_apply, ← mul_assoc] at hmem
    convert hmem using 2; ring
  have hg₀_deg : g₀.natDegree ≤ D - 2 := by
    have hlt3 : Polynomial.X ^ 3 * g₀ ∈ Polynomial.degreeLT F (D + 2) := hW'_deg hX3g₀_W'
    have hne3 : Polynomial.X ^ 3 * g₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) hg₀_mon.ne_zero
    have hdeg3 : (Polynomial.X ^ 3 * g₀).natDegree < D + 2 :=
      Polynomial.natDegree_lt_iff_degree_lt hne3 |>.mpr (Polynomial.mem_degreeLT.mp hlt3)
    rw [Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero) hg₀_mon.ne_zero,
      Polynomial.natDegree_X_pow] at hdeg3
    omega
  let ψ : Polynomial.degreeLT F 3 →ₗ[F] F[X] :=
    (LinearMap.mulLeft F g₀).comp (Polynomial.degreeLT F 3).subtype
  have hψ_inj : Function.Injective ψ := fun b₁ b₂ heq ↦ Subtype.ext
    (mul_right_injective₀ hg₀_mon.ne_zero heq)
  have hψ_le : Submodule.map ψ ⊤ ≤ W₀ := by
    rintro p ⟨b, -, rfl⟩
    change g₀ * b.1 ∈ W₀
    have hb_deg : b.1.degree < (3 : ℕ) := Polynomial.mem_degreeLT.mp b.2
    have hb_eq : b.1 = Polynomial.C (b.1.coeff 0) + Polynomial.C (b.1.coeff 1) * Polynomial.X +
        Polynomial.C (b.1.coeff 2) * Polynomial.X ^ 2 := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · simp
      · have hrhs : (Polynomial.C (b.1.coeff 0) + Polynomial.C (b.1.coeff 1) * Polynomial.X +
            Polynomial.C (b.1.coeff 2) * Polynomial.X ^ 2).coeff (n + 3) = 0 := by
          simp
        rw [hrhs]
        by_contra hne0
        have hle : ((n + 3 : ℕ) : WithBot ℕ) ≤ b.1.degree := Polynomial.le_degree_of_ne_zero hne0
        have hlt_w : ((n + 3 : ℕ) : WithBot ℕ) < ((3 : ℕ) : WithBot ℕ) := hle.trans_lt hb_deg
        have hlt_nat : n + 3 < 3 := WithBot.coe_lt_coe.mp hlt_w
        omega
    rw [hb_eq]
    have hrew : g₀ * (Polynomial.C (b.1.coeff 0) + Polynomial.C (b.1.coeff 1) * Polynomial.X +
        Polynomial.C (b.1.coeff 2) * Polynomial.X ^ 2) =
        b.1.coeff 0 • g₀ + b.1.coeff 1 • (Polynomial.X * g₀) +
          b.1.coeff 2 • (Polynomial.X ^ 2 * g₀) := by
      simp only [Polynomial.smul_eq_C_mul]; ring
    rw [hrew]
    exact W₀.add_mem (W₀.add_mem (W₀.smul_mem _ hg₀_W₀) (W₀.smul_mem _ hXg₀_W₀))
      (W₀.smul_mem _ hX2g₀_W₀)
  have hψ_eq : Submodule.map ψ ⊤ = W₀ := by
    refine Submodule.eq_of_le_of_finrank_eq hψ_le ?_
    rw [Submodule.map_top, LinearMap.finrank_range_of_inj hψ_inj, finrank_degreeLT, hW₀_dim]
  refine ⟨g₀, hg₀_mon, hg₀_deg, fun f hf_mon hf_deg hf_W ↦ ?_⟩
  have hf_W₀ : f ∈ W₀ := hblock_in_W₀ f hf_mon.ne_zero hf_deg hf_W
  rw [← hψ_eq] at hf_W₀
  obtain ⟨b, -, hfb⟩ := Submodule.mem_map.mp hf_W₀
  have hfb' : g₀ * b.1 = f := hfb
  have hb_ne : b.1 ≠ 0 := fun hb0 ↦ hf_mon.ne_zero (by rw [← hfb', hb0, mul_zero])
  have hb_deg : b.1.natDegree ≤ 2 := by
    have hlt : b.1.natDegree < 3 :=
      Polynomial.natDegree_lt_iff_degree_lt hb_ne |>.mpr (Polynomial.mem_degreeLT.mp b.2)
    omega
  have hb_mon : b.1.Monic := by
    rw [Polynomial.Monic.def]
    have hlc := congrArg Polynomial.leadingCoeff hfb'
    rw [Polynomial.leadingCoeff_mul, hg₀_mon.leadingCoeff, one_mul, hf_mon.leadingCoeff] at hlc
    exact hlc
  exact ⟨b.1, mem_standardMonicFamily_iff.mpr ⟨hb_mon, hb_deg⟩, hfb'.symm⟩

end ShiftStructure

section AdjointPreimage

private lemma exists_surjective_adjoint_of_monic_generator {F : Type*} [Field F]
    {D : ℕ} (hD : 3 ≤ D) {g₀ : F[X]} (hg₀_mon : g₀.Monic) (hg₀_deg : g₀.natDegree ≤ D - 2) :
    ∃ π : Polynomial.degreeLT F (D + 2) →ₗ[F] Polynomial.degreeLT F (2 + 2),
      Function.Surjective π ∧
      ∀ (a : F[X]), a.natDegree ≤ 2 → ∀ x : Polynomial.degreeLT F (D + 2),
        x ∈ circulantKernel F D 2 (g₀ * a) ↔ π x ∈ circulantKernel F 2 2 a := by
  let μ : Polynomial.degreeLT F (2 + 2) →ₗ[F] Polynomial.degreeLT F (D + 2) :=
    { toFun := fun b ↦ ⟨g₀ * b.1, by
        by_cases hb0 : b.1 = 0
        · simp [hb0]
        · rw [Polynomial.mem_degreeLT,
            ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hg₀_mon.ne_zero hb0),
            Polynomial.natDegree_mul hg₀_mon.ne_zero hb0]
          have hblt : b.1.natDegree < 2 + 2 :=
            Polynomial.natDegree_lt_iff_degree_lt hb0 |>.mpr (Polynomial.mem_degreeLT.mp b.2)
          omega⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (mul_add g₀ b₁.1 b₂.1)
      map_smul' := fun c b ↦ Subtype.ext (mul_smul_comm c g₀ b.1) }
  have hμ_inj : Function.Injective μ := fun b₁ b₂ heq ↦
    Subtype.ext (mul_right_injective₀ hg₀_mon.ne_zero (Subtype.ext_iff.mp heq))
  let π : Polynomial.degreeLT F (D + 2) →ₗ[F] Polynomial.degreeLT F (2 + 2) :=
    (coeffPairingEquiv F (2 + 2)).symm.toLinearMap.comp
      (μ.dualMap.comp (coeffPairingEquiv F (D + 2)).toLinearMap)
  have hπ_surj : Function.Surjective π :=
    (coeffPairingEquiv F (2 + 2)).symm.surjective.comp
      ((LinearMap.dualMap_surjective_of_injective hμ_inj).comp
        (coeffPairingEquiv F (D + 2)).surjective)
  have hadj : ∀ (b : Polynomial.degreeLT F (2 + 2)) (x : Polynomial.degreeLT F (D + 2)),
      coeffPairing F (D + 2) (μ b) x = coeffPairing F (2 + 2) b (π x) := by
    intro b x
    have hπx : coeffPairingEquiv F (2 + 2) (π x) = μ.dualMap (coeffPairingEquiv F (D + 2) x) :=
      (coeffPairingEquiv F (2 + 2)).apply_symm_apply _
    rw [coeffPairing_symm F (2 + 2) b (π x), ← coeffPairingEquiv_apply F (π x) b, hπx,
      LinearMap.dualMap_apply, coeffPairingEquiv_apply, coeffPairing_symm F (D + 2)]
  refine ⟨π, hπ_surj, fun a ha_deg x ↦ ?_⟩
  rw [circulantKernel_def, circulantKernel_def, mem_perpSubspace_iff, mem_perpSubspace_iff]
  constructor
  · intro hx u hu
    rw [← hadj u x]
    apply hx
    rw [← SetLike.mem_coe, circulantBlock_def] at hu ⊢
    obtain ⟨c, hc, hcu⟩ := hu
    refine ⟨c, hc, ?_⟩
    change g₀ * u.1 = g₀ * a * c
    rw [hcu, mul_assoc]
  · intro hx v hv
    rw [← SetLike.mem_coe, circulantBlock_def] at hv
    obtain ⟨c, hc, hcv⟩ := hv
    have hac_deg : a * c ∈ Polynomial.degreeLT F (2 + 2) :=
      mul_mem_degreeLT_of_natDegree_le F ha_deg hc
    let u : Polynomial.degreeLT F (2 + 2) := ⟨a * c, hac_deg⟩
    have hu_cb : u ∈ circulantBlock F 2 2 a := by
      rw [← SetLike.mem_coe, circulantBlock_def]; exact ⟨c, hc, rfl⟩
    have hv_eq : v = μ u := Subtype.ext (by
      change v.1 = g₀ * (a * c)
      rw [hcv, mul_assoc])
    rw [hv_eq, hadj u x]
    exact hx u hu_cb

private lemma ncard_preimage_of_surjective_linear {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (hD : 3 ≤ D)
    (π : Polynomial.degreeLT F (D + 2) →ₗ[F] Polynomial.degreeLT F (2 + 2))
    (hπ : Function.Surjective π) (E : Set (Polynomial.degreeLT F (2 + 2))) :
    (π ⁻¹' E).ncard = E.ncard * Fintype.card F ^ (D - 2) := by
  classical
  have hker_dim : Module.finrank F (LinearMap.ker π) = D - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, finrank_degreeLT, finrank_degreeLT] at hrn
    omega
  have hker_card : Fintype.card (LinearMap.ker π) = Fintype.card F ^ (D - 2) := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule, hker_dim]
  have hfib : ∀ y : Polynomial.degreeLT F (2 + 2),
      (Finset.univ.filter (fun x ↦ π x = y)).card = Fintype.card F ^ (D - 2) := by
    intro y
    obtain ⟨x₀, rfl⟩ := hπ y
    rw [← hker_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (z : LinearMap.ker π) _ ↦ x₀ + z.1)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, LinearMap.mem_ker.mp z.2, add_zero]⟩)
      (fun z₁ _ z₂ _ heq ↦ Subtype.ext (add_left_cancel heq))
      (fun x hx ↦ ⟨⟨x - x₀, LinearMap.mem_ker.mpr (by
        rw [map_sub, (Finset.mem_filter.mp hx).2, sub_self])⟩,
        Finset.mem_univ _, add_sub_cancel x₀ x⟩)
  let preF : Finset (Polynomial.degreeLT F (D + 2)) :=
    Finset.univ.filter (fun x ↦ π x ∈ E.toFinset)
  have hpre_eq : (π ⁻¹' E).ncard = preF.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp [preF]
  rw [hpre_eq, Set.ncard_eq_toFinset_card' E]
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (s := preF) (t := E.toFinset)
    (fun x hx ↦ (Finset.mem_filter.mp hx).2)]
  have hcongr : ∀ y ∈ E.toFinset,
      (preF.filter (fun x ↦ π x = y)).card = Fintype.card F ^ (D - 2) := by
    intro y hy
    dsimp [preF]
    rw [Finset.filter_filter]
    have heq : Finset.filter (fun a ↦ π a ∈ E.toFinset ∧ π a = y) Finset.univ =
        Finset.filter (fun a ↦ π a = y) Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩
    rw [heq, hfib y]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]

end AdjointPreimage

section LargeSunflowerBound

private lemma ncard_biUnion_le_sum {ι α : Type*} [Finite α] (s : Finset ι) (t : ι → Set α) :
    (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s, (t i).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (⋃ i ∈ s, t i).toFinset = s.biUnion fun i ↦ (t i).toFinset := by
    ext x; simp
  rw [Set.ncard_eq_toFinset_card', heq]
  exact (Finset.card_biUnion_le).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card' (t i)).symm)

private lemma ncard_biUnion_eq_sum_of_disjoint {ι α : Type*} [Finite α] (s : Finset ι)
    (t : ι → Set α) (hd : (s : Set ι).PairwiseDisjoint t) :
    (⋃ i ∈ s, t i).ncard = ∑ i ∈ s, (t i).ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (⋃ i ∈ s, t i).toFinset = s.biUnion fun i ↦ (t i).toFinset := by
    ext x; simp
  have hd_f : (s : Set ι).PairwiseDisjoint fun i ↦ (t i).toFinset := by
    intro i hi j hj hij
    change Disjoint (t i).toFinset (t j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hd hi hj hij) (Set.mem_toFinset.mp hxi) (Set.mem_toFinset.mp hxj)
  rw [Set.ncard_eq_toFinset_card', heq, Finset.card_biUnion hd_f]
  exact Finset.sum_congr rfl fun i _ ↦ (Set.ncard_eq_toFinset_card' (t i)).symm

private lemma ineqB_contradiction {qR rR f0R RR : ℝ}
    (hq2 : 2 ≤ qR) (hr_ge : qR + 2 ≤ rR) (hr_le : rR ≤ f0R)
    (hf0_le : f0R ≤ qR ^ 2 - qR - 1)
    (hR_le : RR ≤ qR ^ 2 + qR - 1)
    (hB : qR ^ 5 ≤ rR * qR ^ 3 - (rR - 1) * qR + (f0R - rR) * (qR ^ 3 - qR ^ 2) +
      (RR - f0R) * (qR ^ 3 - rR * qR + rR - 1)) : False := by
  have hcoef_R : 0 ≤ qR ^ 3 - rR * qR + rR - 1 := by
    have hr_q2 : rR ≤ qR ^ 2 := hr_le.trans (by linarith)
    have hrmul : rR * (qR - 1) ≤ qR ^ 2 * (qR - 1) :=
      mul_le_mul_of_nonneg_right hr_q2 (by linarith)
    have hq3_id : qR ^ 3 - (qR ^ 2 * (qR - 1) + 1) = (qR - 1) * (qR + 1) := by ring
    have hpos3 : 0 ≤ (qR - 1) * (qR + 1) := mul_nonneg (by linarith) (by linarith)
    have hsub_id : qR ^ 3 - rR * qR + rR - 1 = qR ^ 3 - 1 - rR * (qR - 1) := by ring
    linarith
  have hstep1 : (RR - f0R) * (qR ^ 3 - rR * qR + rR - 1) ≤
      (qR ^ 2 + qR - 1 - f0R) * (qR ^ 3 - rR * qR + rR - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hcoef_R
  have hcoef_F0 : 0 ≤ (qR ^ 3 - qR ^ 2) - (qR ^ 3 - rR * qR + rR - 1) := by
    have hid : (qR ^ 3 - qR ^ 2) - (qR ^ 3 - rR * qR + rR - 1) =
        (qR - 1) * (rR - (qR + 1)) := by ring
    rw [hid]; exact mul_nonneg (by linarith) (by linarith)
  have hstep2 :
      rR * qR ^ 3 - (rR - 1) * qR + (f0R - rR) * (qR ^ 3 - qR ^ 2) +
        (qR ^ 2 + qR - 1 - f0R) * (qR ^ 3 - rR * qR + rR - 1) ≤
      rR * qR ^ 3 - (rR - 1) * qR + (qR ^ 2 - qR - 1 - rR) * (qR ^ 3 - qR ^ 2) +
        2 * qR * (qR ^ 3 - rR * qR + rR - 1) := by
    have hdiff :
        (rR * qR ^ 3 - (rR - 1) * qR + (qR ^ 2 - qR - 1 - rR) * (qR ^ 3 - qR ^ 2) +
          2 * qR * (qR ^ 3 - rR * qR + rR - 1)) -
        (rR * qR ^ 3 - (rR - 1) * qR + (f0R - rR) * (qR ^ 3 - qR ^ 2) +
          (qR ^ 2 + qR - 1 - f0R) * (qR ^ 3 - rR * qR + rR - 1)) =
        (qR ^ 2 - qR - 1 - f0R) * ((qR ^ 3 - qR ^ 2) - (qR ^ 3 - rR * qR + rR - 1)) := by
      ring
    have hnn := mul_nonneg (by linarith : 0 ≤ qR ^ 2 - qR - 1 - f0R) hcoef_F0
    linarith
  have hstep3 :
      rR * qR ^ 3 - (rR - 1) * qR + (qR ^ 2 - qR - 1 - rR) * (qR ^ 3 - qR ^ 2) +
        2 * qR * (qR ^ 3 - rR * qR + rR - 1) ≤
      qR ^ 5 - qR ^ 3 + qR := by
    have hdiff :
        (qR ^ 5 - qR ^ 3 + qR) -
        (rR * qR ^ 3 - (rR - 1) * qR + (qR ^ 2 - qR - 1 - rR) * (qR ^ 3 - qR ^ 2) +
          2 * qR * (qR ^ 3 - rR * qR + rR - 1)) =
        qR * (qR - 1) * (rR - (qR + 2)) := by ring
    have hnn : 0 ≤ qR * (qR - 1) * (rR - (qR + 2)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hstrict : qR ^ 5 - qR ^ 3 + qR < qR ^ 5 := by
    have hid_s : qR ^ 5 - (qR ^ 5 - qR ^ 3 + qR) = qR * (qR - 1) * (qR + 1) := by ring
    have hpos_p : 0 < qR * (qR - 1) * (qR + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  linarith

private lemma overlap_ge_of_not_le_core {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (hD : 3 ≤ D) {S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))}
    (hS_ne : 1 ≤ S.card)
    (hS_dim : ∀ K' ∈ S, Module.finrank F K' = D)
    {C : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hC_dim : Module.finrank F C = D - 2)
    (hC_pair : ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → K₁ ⊓ K₂ = C)
    {K : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hK_dim : Module.finrank F K = D) (hCK : ¬ C ≤ K) :
    (S.card : ℝ) * (Fintype.card F : ℝ) ^ (D - 2) -
      ((S.card : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 3) ≤
      (((K : Set (Polynomial.degreeLT F (D + 2))) ∩
        ⋃ K' ∈ S, (K' : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let U : Fin S.card → Submodule F (Polynomial.degreeLT F (D + 2)) := fun i ↦ (eS i).1 ⊓ K
  let L : Submodule F (Polynomial.degreeLT F (D + 2)) := C ⊓ K
  have hsun : IsSubspaceSunflower U L := by
    rw [isSubspaceSunflower_iff]
    intro i j hij
    have hne : (eS i).1 ≠ (eS j).1 := fun h ↦ hij (eS.injective (Subtype.ext h))
    have hpair := hC_pair _ (eS i).2 _ (eS j).2 hne
    calc ((eS i).1 ⊓ K) ⊓ ((eS j).1 ⊓ K)
      _ = ((eS i).1 ⊓ (eS j).1) ⊓ K := by ac_rfl
      _ = C ⊓ K := by rw [hpair]
  have hset_eq : (⋃ i : Fin S.card, (U i : Set (Polynomial.degreeLT F (D + 2)))) =
      (K : Set (Polynomial.degreeLT F (D + 2))) ∩
        ⋃ K' ∈ S, (K' : Set (Polynomial.degreeLT F (D + 2))) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_inf, Set.mem_inter_iff, U]
    constructor
    · rintro ⟨i, hx1, hxK⟩; exact ⟨hxK, (eS i).1, (eS i).2, hx1⟩
    · rintro ⟨hxK, K', hK'S, hx1⟩; exact ⟨eS.symm ⟨K', hK'S⟩, by simpa using hx1, hxK⟩
  rw [← hset_eq, sunflower_union_ncard_eq hS_ne U L hsun]
  have hU_ge : ∀ i : Fin S.card,
      (Fintype.card F : ℝ) ^ (D - 2) ≤ (Nat.card (U i) : ℝ) := by
    intro i
    have hdim_ge : D - 2 ≤ Module.finrank F (U i) :=
      finrank_inf_ge_of_codim_two ((eS i).1) K (hS_dim _ (eS i).2) hK_dim
        (finrank_degreeLT F (D + 2))
    rw [natCard_submodule, Nat.cast_pow]
    exact pow_le_pow_right₀ (one_lt_card_field_real F).le hdim_ge
  have hsum_ge : (S.card : ℝ) * (Fintype.card F : ℝ) ^ (D - 2) ≤
      ∑ i : Fin S.card, (Nat.card (U i) : ℝ) := by
    calc (S.card : ℝ) * (Fintype.card F : ℝ) ^ (D - 2)
      _ = ∑ _ : Fin S.card, (Fintype.card F : ℝ) ^ (D - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin S.card, (Nat.card (U i) : ℝ) := Finset.sum_le_sum fun i _ ↦ hU_ge i
  have hL_lt : L < C := lt_of_le_of_ne inf_le_left fun heq ↦ hCK (heq ▸ inf_le_right)
  have hL_dim : Module.finrank F L ≤ D - 3 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hL_lt
    omega
  have hL_le : (Nat.card L : ℝ) ≤ (Fintype.card F : ℝ) ^ (D - 3) := by
    rw [natCard_submodule, Nat.cast_pow]
    exact pow_le_pow_right₀ (one_lt_card_field_real F).le hL_dim
  have hr_nonneg : 0 ≤ (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_ne
    linarith
  linarith [mul_le_mul_of_nonneg_left hL_le hr_nonneg]

private lemma overlap_ge_of_not_mem_maxSunflower {F : Type*} [Field F] [Fintype F]
    {D : ℕ} (hD : 2 ≤ D) {cF : Finset F[X]}
    {S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))}
    (hS_sub : S ⊆ kernelSet F D cF)
    (hS_dim : ∀ K' ∈ kernelSet F D cF, Module.finrank F K' = D)
    {C : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hC_card : (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2))
    (hC_dim : Module.finrank F C = D - 2)
    (hC_pair : ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → K₁ ⊓ K₂ = C)
    (hS_max : S.card = maxCodimFourSunflower F D cF)
    (hS_ge : Fintype.card F + 1 ≤ S.card)
    {K : Submodule F (Polynomial.degreeLT F (D + 2))}
    (hK_mem : K ∈ kernelSet F D cF) (hK_not : K ∉ S) :
    (Fintype.card F : ℝ) ^ (D - 1) ≤
      (((K : Set (Polynomial.degreeLT F (D + 2))) ∩
        ⋃ K' ∈ S, (K' : Set (Polynomial.degreeLT F (D + 2)))).ncard : ℝ) := by
  classical
  by_cases hCK : C ≤ K
  · have hex : ∃ K' ∈ S, K' ⊓ K ≠ C := by
      by_contra hnone; push Not at hnone
      have hsun' : IsCodimFourSunflower F D (insert K S) := by
        rw [isCodimFourSunflower_iff]
        refine ⟨C, hC_card, fun K₁ h₁ K₂ h₂ hne ↦ ?_⟩
        rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂S
        · exact absurd rfl hne
        · rw [inf_comm]; exact hnone K₂ h₂S
        · exact hnone K₁ h₁S
        · exact hC_pair K₁ h₁S K₂ h₂S hne
      have hle := card_le_maxCodimFourSunflower (Finset.insert_subset hK_mem hS_sub) hsun'
      rw [Finset.card_insert_of_notMem hK_not, hS_max] at hle
      omega
    obtain ⟨K', hK'S, hneC⟩ := hex
    have hC_le_inf : C ≤ K' ⊓ K := le_inf
      (by
        have hcard2 : 1 < S.card := by have := two_le_card_field F; omega
        obtain ⟨K₂, hK₂S, hne2⟩ := Finset.exists_mem_ne hcard2 K'
        rw [← hC_pair K' hK'S K₂ hK₂S hne2.symm]; exact inf_le_left) hCK
    have hlt_inf : C < K' ⊓ K := lt_of_le_of_ne hC_le_inf hneC.symm
    have hdim_ge : D - 1 ≤ Module.finrank F ↥(K' ⊓ K) := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hlt_inf
      omega
    have hsub : ((K' ⊓ K : Submodule F (Polynomial.degreeLT F (D + 2))) :
        Set (Polynomial.degreeLT F (D + 2))) ⊆
        (K : Set (Polynomial.degreeLT F (D + 2))) ∩
          ⋃ L ∈ S, (L : Set (Polynomial.degreeLT F (D + 2))) := by
      intro x hx
      exact ⟨hx.2, Set.mem_biUnion hK'S hx.1⟩
    have hncard_le : ((K' ⊓ K : Submodule F (Polynomial.degreeLT F (D + 2))) :
        Set (Polynomial.degreeLT F (D + 2))).ncard ≤
        ((K : Set (Polynomial.degreeLT F (D + 2))) ∩
          ⋃ L ∈ S, (L : Set (Polynomial.degreeLT F (D + 2)))).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    calc (Fintype.card F : ℝ) ^ (D - 1)
      _ ≤ (Fintype.card F : ℝ) ^ Module.finrank F ↥(K' ⊓ K) :=
        pow_le_pow_right₀ (one_lt_card_field_real F).le hdim_ge
      _ = (((K' ⊓ K : Submodule F (Polynomial.degreeLT F (D + 2))) :
            Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) := by
        rw [← Nat.card_coe_set_eq]
        change _ = (Nat.card ↥(K' ⊓ K) : ℝ)
        rw [natCard_submodule, Nat.cast_pow]
      _ ≤ _ := by exact_mod_cast hncard_le
  · have hD3 : 3 ≤ D := by
      by_contra hlt3
      have hC_zero : Module.finrank F C = 0 := by omega
      rw [Submodule.finrank_eq_zero.mp hC_zero] at hCK
      exact hCK bot_le
    have hov := overlap_ge_of_not_le_core hD3 (by omega)
      (fun K' hK' ↦ hS_dim K' (hS_sub hK')) hC_dim hC_pair (hS_dim K hK_mem) hCK
    have hq_ge : (Fintype.card F : ℝ) + 1 ≤ S.card := by exact_mod_cast hS_ge
    have hpow1 : (Fintype.card F : ℝ) ^ (D - 2) =
        (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (D - 3) := by
      rw [← pow_succ', show D - 3 + 1 = D - 2 by omega]
    have hpow2 : (Fintype.card F : ℝ) ^ (D - 1) =
        (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (D - 3) := by
      rw [← pow_add, show 2 + (D - 3) = D - 1 by omega]
    have hq_gt1 : (1 : ℝ) < Fintype.card F := one_lt_card_field_real F
    have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (D - 3) :=
      pow_pos (card_field_pos_real F) _
    rw [hpow1] at hov
    rw [hpow2]
    have hid_ov :
        ((S.card : ℝ) * ((Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (D - 3)) -
          ((S.card : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 3)) -
          (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (D - 3) =
        ((S.card : ℝ) - ((Fintype.card F : ℝ) + 1)) * ((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ (D - 3) := by ring
    have hnn_ov : 0 ≤ ((S.card : ℝ) - ((Fintype.card F : ℝ) + 1)) *
        ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 3) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpow_pos.le
    linarith

/-- Self-contained covering size lower bound for large codimension-four sunflowers: if a $k = 2$
covering family $\mathcal{F}$ of nonzero polynomials of degree at most $D$ over a finite field $F$
satisfies `Fintype.card F + 1 ≤ maxCodimFourSunflower F D cF`, then
$$|\mathcal{F}| \ge |F|^2 + |F|.$$ -/
theorem card_ge_sq_add_of_q_add_one_le_sunflower {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr_ge : Fintype.card F + 1 ≤ maxCodimFourSunflower F D cF) :
    Fintype.card F ^ 2 + Fintype.card F ≤ cF.card := by
  classical
  let cFm : Finset F[X] := monicFamily F cF
  suffices hmain : Fintype.card F ^ 2 + Fintype.card F ≤ cFm.card from
    hmain.trans (card_monicFamily_le cF)
  have hmon_m : ∀ f ∈ cFm, f.Monic := fun f hf ↦ by
    obtain ⟨g, hg, rfl⟩ := mem_monicFamily_iff.mp hf
    exact monic_toMonic (hne g hg)
  have hne_m : ∀ f ∈ cFm, f ≠ 0 := fun f hf ↦ (hmon_m f hf).ne_zero
  have hdeg_m : ∀ f ∈ cFm, f.natDegree ≤ D := fun f hf ↦ by
    obtain ⟨g, hg, rfl⟩ := mem_monicFamily_iff.mp hf
    exact (natDegree_toMonic g).trans_le (hdeg g hg)
  have hlt_m : loneliness F cFm < (Fintype.card F : ℝ) ^ (-2 : ℤ) := by
    rwa [loneliness_monicFamily F hne]
  have hr_m : Fintype.card F + 1 ≤ maxCodimFourSunflower F D cFm := by
    rwa [maxCodimFourSunflower_monicFamily D hne]
  have hD2 : 2 ≤ D := two_le_deg_of_covering_two hne_m hdeg_m hlt_m
  have hq2 : 2 ≤ Fintype.card F := two_le_card_field F
  have hq_pos : (0 : ℝ) < Fintype.card F := card_field_pos_real F
  by_cases hD_eq2 : D = 2
  · subst hD_eq2
    have heq_std : cFm = standardMonicFamily F 2 := by
      have hm := monicFamily_eq_standardMonicFamily_of_deg_two hne_m hdeg_m hlt_m
      have hidem : monicFamily F cFm = cFm := by
        ext f; simp only [mem_monicFamily_iff]
        exact ⟨fun ⟨g, hg, hfg⟩ ↦ by rw [← hfg, toMonic_of_monic (hmon_m g hg)]; exact hg,
          fun hf ↦ ⟨f, hf, toMonic_of_monic (hmon_m f hf)⟩⟩
      exact hidem ▸ hm
    have hcard_std : cFm.card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
      rw [heq_std, card_standardMonicFamily, projectiveThreshold_succ, projectiveThreshold_succ,
        projectiveThreshold_zero, pow_one]
      ring
    omega
  have hD3 : 3 ≤ D := by omega
  set r := maxCodimFourSunflower F D cFm
  obtain ⟨S, hS_sub, hS_sun, hS_card⟩ := exists_codimFourSunflower_eq_max
    (cF := cFm) (D := D) (by omega : 1 ≤ r)
  have hS_eq_r : S.card = r := hS_card
  obtain ⟨C, hC_card, hC_pair⟩ := isCodimFourSunflower_iff.mp hS_sun
  have hC_dim : Module.finrank F C = D - 2 := by
    have hz := finrank_eq_of_natCard_eq_zpow hC_card; omega
  have hS_dim : ∀ K ∈ kernelSet F D cFm, Module.finrank F K = D := by
    rintro K hK
    obtain ⟨f, hf, rfl⟩ := mem_kernelSet_iff.mp hK
    exact finrank_circulantKernel F (hne_m f hf) (hdeg_m f hf)
  have hker_card : (kernelSet F D cFm).card = cFm.card :=
    card_kernelSet_eq_card_of_monic hmon_m hdeg_m
  let US : Set (Polynomial.degreeLT F (D + 2)) :=
    ⋃ K' ∈ S, (K' : Set (Polynomial.degreeLT F (D + 2)))
  have hUS_card : (US.ncard : ℝ) =
      (r : ℝ) * (Fintype.card F : ℝ) ^ D -
        ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 2) := by
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hsun' : IsSubspaceSunflower (fun i : Fin S.card ↦ (eS i).1) C := by
      rw [isSubspaceSunflower_iff]
      intro i j hij
      exact hC_pair _ (eS i).2 _ (eS j).2 fun h ↦ hij (eS.injective (Subtype.ext h))
    have heqU : US = ⋃ i : Fin S.card, ((eS i).1 : Set (Polynomial.degreeLT F (D + 2))) := by
      ext x; simp only [US, Set.mem_iUnion, SetLike.mem_coe]
      exact ⟨fun ⟨K', hK', hx⟩ ↦ ⟨eS.symm ⟨K', hK'⟩, by simpa using hx⟩,
        fun ⟨i, hx⟩ ↦ ⟨(eS i).1, (eS i).2, hx⟩⟩
    rw [heqU, sunflower_union_ncard_eq (by omega) _ C hsun']
    have hsum : (∑ i : Fin S.card, (Nat.card (eS i).1 : ℝ)) =
        (S.card : ℝ) * (Fintype.card F : ℝ) ^ D := by
      have ht : ∀ i : Fin S.card, (Nat.card (eS i).1 : ℝ) = (Fintype.card F : ℝ) ^ D := fun i ↦ by
        rw [natCard_submodule, hS_dim _ (hS_sub (eS i).2), Nat.cast_pow]
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hC_nat : (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ (D - 2) := by
      rw [natCard_submodule, hC_dim, Nat.cast_pow]
    rw [hsum, hC_nat, hS_eq_r]
  have hcov_univ : (⋃ K ∈ kernelSet F D cFm,
      (K : Set (Polynomial.degreeLT F (D + 2)))) = Set.univ := by
    have hcov := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg_m).mp hlt_m
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ f ∈ cFm, (circulantKernel F D 2 f : Set (Polynomial.degreeLT F (D + 2))) :=
      hcov ▸ Set.mem_univ x
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨circulantKernel F D 2 f, mem_kernelSet_iff.mpr ⟨f, hf, rfl⟩, hxf⟩
  have huniv_card : ((Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) =
      (Fintype.card F : ℝ) ^ (D + 2) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_degreeLT, Nat.cast_pow]
  have hsdiff_card : ∀ K ∈ kernelSet F D cFm,
      (((K : Set (Polynomial.degreeLT F (D + 2))) \ US).ncard : ℝ) =
        (Fintype.card F : ℝ) ^ D -
          (((K : Set (Polynomial.degreeLT F (D + 2))) ∩ US).ncard : ℝ) := by
    intro K hK
    let KS : Set (Polynomial.degreeLT F (D + 2)) := K
    have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard KS US (Set.toFinite _)
    have hK_c : (KS.ncard : ℝ) = (Fintype.card F : ℝ) ^ D := by
      dsimp [KS]; rw [ncard_submodule_eq_pow, hS_dim K hK, zpow_natCast]
    have hadd_r : ((KS ∩ US).ncard : ℝ) + ((KS \ US).ncard : ℝ) = (KS.ncard : ℝ) := by
      exact_mod_cast hadd
    linarith
  rcases eq_or_lt_of_le hr_m with hr_eq | hr_gt
  · have hr_val : r = Fintype.card F + 1 := hr_eq.symm
    let remK := kernelSet F D cFm \ S
    have hunion_split : (Set.univ : Set (Polynomial.degreeLT F (D + 2))) =
        US ∪ ⋃ K ∈ remK, ((K : Set (Polynomial.degreeLT F (D + 2))) \ US) := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, true_iff]
      by_cases hxU : x ∈ US
      · exact Or.inl hxU
      · right
        have hxA : x ∈ ⋃ K ∈ kernelSet F D cFm, (K : Set _) := hcov_univ ▸ Set.mem_univ x
        obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hxA
        have hK_not : K ∉ S := fun hKS ↦ hxU (Set.mem_biUnion hKS hxK)
        exact ⟨K, Finset.mem_sdiff.mpr ⟨hK, hK_not⟩, hxK, hxU⟩
    have hbound1 : ((Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) ≤
        (US.ncard : ℝ) + ∑ K ∈ remK, (((K : Set _) \ US).ncard : ℝ) := by
      have h1 : (Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard ≤
          US.ncard + (⋃ K ∈ remK, ((K : Set _) \ US)).ncard := by
        conv_lhs => rw [hunion_split]
        exact Set.ncard_union_le _ _
      have h2 : (⋃ K ∈ remK, ((K : Set _) \ US)).ncard ≤
          ∑ K ∈ remK, ((K : Set _) \ US).ncard := ncard_biUnion_le_sum remK _
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have hterm_le : ∀ K ∈ remK,
        (((K : Set _) \ US).ncard : ℝ) ≤
          (Fintype.card F : ℝ) ^ D - (Fintype.card F : ℝ) ^ (D - 1) := by
      intro K hKr
      obtain ⟨hK_mem, hK_not⟩ := Finset.mem_sdiff.mp hKr
      rw [hsdiff_card K hK_mem]
      have hov := overlap_ge_of_not_mem_maxSunflower hD2 hS_sub hS_dim hC_card hC_dim hC_pair
        hS_card (hS_eq_r.symm ▸ hr_m) hK_mem hK_not
      linarith
    have hsum_le : ∑ K ∈ remK, (((K : Set _) \ US).ncard : ℝ) ≤
        (remK.card : ℝ) * ((Fintype.card F : ℝ) ^ D - (Fintype.card F : ℝ) ^ (D - 1)) := by
      calc ∑ K ∈ remK, (((K : Set _) \ US).ncard : ℝ)
        _ ≤ ∑ _ ∈ remK, ((Fintype.card F : ℝ) ^ D - (Fintype.card F : ℝ) ^ (D - 1)) :=
          Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hrem_card : (remK.card : ℝ) = (cFm.card : ℝ) - (r : ℝ) := by
      have hc : remK.card = (kernelSet F D cFm).card - S.card := by
        dsimp [remK]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
      have hle_c : S.card ≤ (kernelSet F D cFm).card := Finset.card_le_card hS_sub
      rw [hc, Nat.cast_sub hle_c, hker_card, hS_eq_r]
    rw [huniv_card, hUS_card] at hbound1
    have htot : (Fintype.card F : ℝ) ^ (D + 2) ≤
        (r : ℝ) * (Fintype.card F : ℝ) ^ D - ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 2) +
          (remK.card : ℝ) * ((Fintype.card F : ℝ) ^ D - (Fintype.card F : ℝ) ^ (D - 1)) := by
      linarith
    rw [hrem_card, hr_val] at htot
    push_cast at htot
    set qR : ℝ := (Fintype.card F : ℝ)
    have hpD2 : qR ^ D = qR ^ 2 * qR ^ (D - 2) := by
      rw [← pow_add, show 2 + (D - 2) = D by omega]
    have hpD1 : qR ^ (D - 1) = qR * qR ^ (D - 2) := by
      rw [← pow_succ', show D - 2 + 1 = D - 1 by omega]
    have hpD4 : qR ^ (D + 2) = qR ^ 4 * qR ^ (D - 2) := by
      rw [← pow_add, show 4 + (D - 2) = D + 2 by omega]
    rw [hpD4, hpD2, hpD1] at htot
    have hp_pos : 0 < qR ^ (D - 2) := pow_pos hq_pos _
    have htot_fact : qR ^ 4 * qR ^ (D - 2) ≤
        ((qR + 1) * qR ^ 2 - qR + ((cFm.card : ℝ) - (qR + 1)) * (qR ^ 2 - qR)) *
          qR ^ (D - 2) := by
      have hid : (qR + 1) * (qR ^ 2 * qR ^ (D - 2)) - (qR + 1 - 1) * qR ^ (D - 2) +
          ((cFm.card : ℝ) - (qR + 1)) * (qR ^ 2 * qR ^ (D - 2) - qR * qR ^ (D - 2)) =
          ((qR + 1) * qR ^ 2 - qR + ((cFm.card : ℝ) - (qR + 1)) * (qR ^ 2 - qR)) *
            qR ^ (D - 2) := by ring
      linarith
    have hdiv := le_of_mul_le_mul_right htot_fact hp_pos
    have hq_gt1 : 1 < qR := one_lt_card_field_real F
    have hdiff_id : ((qR + 1) * qR ^ 2 - qR + ((cFm.card : ℝ) - (qR + 1)) * (qR ^ 2 - qR)) -
        qR ^ 4 = ((cFm.card : ℝ) - (qR ^ 2 + qR)) * (qR ^ 2 - qR) := by ring
    have hnn_prod : 0 ≤ ((cFm.card : ℝ) - (qR ^ 2 + qR)) * (qR ^ 2 - qR) := by linarith
    have hq2q_pos : 0 < qR ^ 2 - qR := by
      have : qR ^ 2 - qR = qR * (qR - 1) := by ring
      rw [this]; exact mul_pos hq_pos (by linarith)
    have hR_ge : qR ^ 2 + qR ≤ (cFm.card : ℝ) := by
      have h0 : 0 ≤ (cFm.card : ℝ) - (qR ^ 2 + qR) :=
        nonneg_of_mul_nonneg_left hnn_prod hq2q_pos
      linarith
    have hR_ge' : ((Fintype.card F ^ 2 + Fintype.card F : ℕ) : ℝ) ≤ (cFm.card : ℝ) := by
      push_cast; exact hR_ge
    exact_mod_cast hR_ge'
  · have hr_ge2 : Fintype.card F + 2 ≤ r := hr_gt
    let W : Submodule F (Polynomial.degreeLT F (D + 2)) := perpSubspace C
    have hW_dim : Module.finrank F W = 4 := by
      rw [finrank_perpSubspace, hC_dim]; omega
    let KS0 : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) :=
      (kernelSet F D cFm).filter fun K ↦ C ≤ K
    let KS1 : Finset (Submodule F (Polynomial.degreeLT F (D + 2))) :=
      (kernelSet F D cFm).filter fun K ↦ ¬ C ≤ K
    have hS_sub_KS0 : S ⊆ KS0 := by
      intro K hKS
      refine Finset.mem_filter.mpr ⟨hS_sub hKS, ?_⟩
      obtain ⟨K₂, hK₂S, hne2⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) K
      rw [← hC_pair K hKS K₂ hK₂S hne2.symm]; exact inf_le_left
    let F0 : Finset F[X] := cFm.filter fun f ↦ C ≤ circulantKernel F D 2 f
    have hF0_card : F0.card = KS0.card := by
      refine Finset.card_bij (fun (f : F[X]) _ ↦ circulantKernel F D 2 f)
        (fun f hf ↦ by
          obtain ⟨hfm, hfC⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨mem_kernelSet_iff.mpr ⟨f, hfm, rfl⟩, hfC⟩)
        (fun f₁ hf₁ f₂ hf₂ heq ↦
          circulantKernel_injOn_monic (by decide : 1 ≤ 2)
            (hmon_m f₁ (Finset.mem_filter.mp hf₁).1) (hdeg_m f₁ (Finset.mem_filter.mp hf₁).1)
            (hmon_m f₂ (Finset.mem_filter.mp hf₂).1) (hdeg_m f₂ (Finset.mem_filter.mp hf₂).1) heq)
        (fun K hK ↦ by
          obtain ⟨hKm, hKC⟩ := Finset.mem_filter.mp hK
          obtain ⟨f, hfm, rfl⟩ := mem_kernelSet_iff.mp hKm
          exact ⟨f, Finset.mem_filter.mpr ⟨hfm, hKC⟩, rfl⟩)
    have hF0_W : ∀ f ∈ F0, circulantBlock F D 2 f ≤ W := by
      intro f hf
      have hfC : C ≤ circulantKernel F D 2 f := (Finset.mem_filter.mp hf).2
      have hp := perpSubspace_antitone hfC
      rw [circulantKernel_def, perpSubspace_perpSubspace] at hp
      exact hp
    have hr_le_F0 : r ≤ F0.card := by
      rw [hF0_card, ← hS_eq_r]; exact Finset.card_le_card hS_sub_KS0
    obtain ⟨g₀, hg₀_mon, hg₀_deg, hg₀_gen⟩ := exists_monic_generator_of_finrank_four hD3 hW_dim
      (fun f hf ↦ hmon_m f (Finset.mem_filter.mp hf).1)
      (fun f hf ↦ hdeg_m f (Finset.mem_filter.mp hf).1)
      hF0_W (by omega : Fintype.card F + 2 ≤ F0.card)
    obtain ⟨π, hπ_surj, hπ_iff⟩ := exists_surjective_adjoint_of_monic_generator hD3 hg₀_mon hg₀_deg
    by_contra hlt_R_nat
    push Not at hlt_R_nat
    have hle_R_nat : cFm.card + 1 ≤ Fintype.card F ^ 2 + Fintype.card F := hlt_R_nat
    have hle_R : (cFm.card : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) - 1 := by
      have hcast : ((cFm.card + 1 : ℕ) : ℝ) ≤ ((Fintype.card F ^ 2 + Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast hle_R_nat
      push_cast at hcast; linarith
    let A0 : Finset F[X] := (standardMonicFamily F 2).filter fun a ↦ g₀ * a ∈ F0
    have hF0_eq_A0 : F0.card = A0.card := by
      symm
      refine Finset.card_bij (fun a _ ↦ g₀ * a)
        (fun a ha ↦ (Finset.mem_filter.mp ha).2)
        (fun a₁ _ a₂ _ heq ↦ mul_left_cancel₀ hg₀_mon.ne_zero heq)
        (fun f hf ↦ by
          obtain ⟨a, ha_std, rfl⟩ := hg₀_gen f (hmon_m f (Finset.mem_filter.mp hf).1)
            (hdeg_m f (Finset.mem_filter.mp hf).1) (hF0_W f hf)
          exact ⟨a, Finset.mem_filter.mpr ⟨ha_std, hf⟩, rfl⟩)
    let miss : Finset F[X] := standardMonicFamily F 2 \ A0
    have hstd_card : (standardMonicFamily F 2).card =
        Fintype.card F ^ 2 + Fintype.card F + 1 := by
      rw [card_standardMonicFamily, projectiveThreshold_succ, projectiveThreshold_succ,
        projectiveThreshold_zero, pow_one]; ring
    have hmiss_card : miss.card = Fintype.card F ^ 2 + Fintype.card F + 1 - F0.card := by
      dsimp [miss]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
        hstd_card, ← hF0_eq_A0]
    let priv4 : F[X] → Set (Polynomial.degreeLT F (2 + 2)) := fun h ↦
      (circulantKernel F 2 2 h : Set (Polynomial.degreeLT F (2 + 2))) \
        ⋃ h' ∈ (standardMonicFamily F 2 : Set F[X]) \ {h},
          (circulantKernel F 2 2 h' : Set (Polynomial.degreeLT F (2 + 2)))
    have hdisj_on : (miss : Set F[X]).PairwiseDisjoint priv4 := by
      intro h₁ hh₁ h₂ _ hne
      change Disjoint (priv4 h₁) (priv4 h₂)
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have hh1_std : h₁ ∈ standardMonicFamily F 2 := (Finset.mem_sdiff.mp hh₁).1
      exact hy2.2 (Set.mem_biUnion ⟨hh1_std, fun hs ↦ hne (Set.mem_singleton_iff.mp hs)⟩ hy1.1)
    let E4 : Set (Polynomial.degreeLT F (2 + 2)) := ⋃ h ∈ miss, priv4 h
    have hE4_card : miss.card * (Fintype.card F - 1) ^ 2 ≤ E4.ncard := by
      rw [ncard_biUnion_eq_sum_of_disjoint miss priv4 hdisj_on]
      have hconst :
          ∑ _ ∈ miss, (Fintype.card F - 1) ^ 2 = miss.card * (Fintype.card F - 1) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum fun h hh ↦ card_private_vectors_v4_ge (Finset.mem_sdiff.mp hh).1
    have hpre_sub : π ⁻¹' E4 ⊆ ⋃ K ∈ KS1, ((K : Set (Polynomial.degreeLT F (D + 2))) \ US) := by
      intro x hxE
      obtain ⟨h, hh_miss, hxh⟩ := Set.mem_iUnion₂.mp hxE
      have hx_not_KS0 : ∀ K ∈ KS0, x ∉ K := by
        intro K hK0 hxK
        obtain ⟨hKm, hKC⟩ := Finset.mem_filter.mp hK0
        obtain ⟨f, hfm, rfl⟩ := mem_kernelSet_iff.mp hKm
        have hf0 : f ∈ F0 := Finset.mem_filter.mpr ⟨hfm, hKC⟩
        obtain ⟨a, ha_std, rfl⟩ := hg₀_gen f (hmon_m f hfm) (hdeg_m f hfm) (hF0_W f hf0)
        have ha_A0 : a ∈ A0 := Finset.mem_filter.mpr ⟨ha_std, hf0⟩
        have ha_ne_h : a ≠ h := fun heq ↦ (Finset.mem_sdiff.mp hh_miss).2 (heq ▸ ha_A0)
        have hπx_a : π x ∈ circulantKernel F 2 2 a :=
          (hπ_iff a (mem_standardMonicFamily_iff.mp ha_std).2 x).mp hxK
        exact hxh.2 (Set.mem_biUnion ⟨ha_std, ha_ne_h⟩ hπx_a)
      have hx_not_US : x ∉ US := by
        intro hxU
        obtain ⟨K', hK'S, hxK'⟩ := Set.mem_iUnion₂.mp hxU
        exact hx_not_KS0 K' (hS_sub_KS0 hK'S) hxK'
      have hx_univ : x ∈ ⋃ K ∈ kernelSet F D cFm, (K : Set _) := hcov_univ ▸ Set.mem_univ x
      obtain ⟨K, hKm, hxK⟩ := Set.mem_iUnion₂.mp hx_univ
      have hK_KS1 : K ∈ KS1 := Finset.mem_filter.mpr ⟨hKm, fun hCK ↦
        hx_not_KS0 K (Finset.mem_filter.mpr ⟨hKm, hCK⟩) hxK⟩
      exact Set.mem_biUnion hK_KS1 ⟨hxK, hx_not_US⟩
    have hKS1_term : ∀ K ∈ KS1,
        (((K : Set (Polynomial.degreeLT F (D + 2))) \ US).ncard : ℝ) ≤
          (Fintype.card F : ℝ) ^ D -
            ((r : ℝ) * (Fintype.card F : ℝ) ^ (D - 2) -
              ((r : ℝ) - 1) * (Fintype.card F : ℝ) ^ (D - 3)) := by
      intro K hK1
      obtain ⟨hKm, hCK⟩ := Finset.mem_filter.mp hK1
      rw [hsdiff_card K hKm]
      have hov := overlap_ge_of_not_le_core hD3 (by omega)
        (fun K' hK' ↦ hS_dim K' (hS_sub hK')) hC_dim hC_pair (hS_dim K hKm) hCK
      rw [hS_eq_r] at hov
      linarith
    have hpart_card : KS0.card + KS1.card = cFm.card := by
      rw [← hker_card]
      exact Finset.card_filter_add_card_filter_not _
    have hF0_le_cFm : F0.card ≤ cFm.card := by rw [hF0_card]; omega
    have hF0_lt_std : F0.card ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by omega
    have hineqA_nat : (π ⁻¹' E4).ncard ≤
        ∑ K ∈ KS1, ((K : Set (Polynomial.degreeLT F (D + 2))) \ US).ncard :=
      (Set.ncard_le_ncard hpre_sub (Set.toFinite _)).trans (ncard_biUnion_le_sum KS1 _)
    set qR : ℝ := (Fintype.card F : ℝ)
    have hineqA_r : (qR ^ 2 + qR + 1 - (F0.card : ℝ)) *
        (qR - 1) ^ 2 * qR ^ (D - 2) ≤
        ((cFm.card : ℝ) - (F0.card : ℝ)) *
          (qR ^ D - ((r : ℝ) * qR ^ (D - 2) - ((r : ℝ) - 1) * qR ^ (D - 3))) := by
      have hpre_c : ((π ⁻¹' E4).ncard : ℝ) = (E4.ncard : ℝ) * qR ^ (D - 2) := by
        rw [ncard_preimage_of_surjective_linear hD3 π hπ_surj E4, Nat.cast_mul, Nat.cast_pow]
      have hmiss_r : (miss.card : ℝ) = qR ^ 2 + qR + 1 - (F0.card : ℝ) := by
        rw [hmiss_card, Nat.cast_sub hF0_lt_std]; push_cast; ring
      have hqm1_r : ((Fintype.card F - 1 : ℕ) : ℝ) = qR - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      have hE4_r : (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 ≤ (E4.ncard : ℝ) := by
        have hc : (miss.card : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 ≤ (E4.ncard : ℝ) := by
          exact_mod_cast hE4_card
        rwa [hmiss_r, hqm1_r] at hc
      have hKS1_c : (KS1.card : ℝ) = (cFm.card : ℝ) - (F0.card : ℝ) := by
        have hc : KS1.card = cFm.card - F0.card := by omega
        rw [hc, Nat.cast_sub hF0_le_cFm]
      calc (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 * qR ^ (D - 2)
        _ ≤ (E4.ncard : ℝ) * qR ^ (D - 2) :=
          mul_le_mul_of_nonneg_right hE4_r (pow_nonneg hq_pos.le _)
        _ = ((π ⁻¹' E4).ncard : ℝ) := hpre_c.symm
        _ ≤ ∑ K ∈ KS1, (((K : Set _) \ US).ncard : ℝ) := by exact_mod_cast hineqA_nat
        _ ≤ ∑ _ ∈ KS1, (qR ^ D - ((r : ℝ) * qR ^ (D - 2) - ((r : ℝ) - 1) * qR ^ (D - 3))) :=
          Finset.sum_le_sum hKS1_term
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hKS1_c]
    have hpD3_D : qR ^ D = qR ^ 3 * qR ^ (D - 3) := by
      rw [← pow_add, show 3 + (D - 3) = D by omega]
    have hpD3_D2 : qR ^ (D - 2) = qR * qR ^ (D - 3) := by
      rw [← pow_succ', show D - 3 + 1 = D - 2 by omega]
    have hpD3_pos : 0 < qR ^ (D - 3) := pow_pos hq_pos _
    have hr_ge2_r : qR + 2 ≤ (r : ℝ) := by
      change (Fintype.card F : ℝ) + 2 ≤ (r : ℝ); exact_mod_cast hr_ge2
    have hq_gt1 : 1 < qR := one_lt_card_field_real F
    have hF0_le_cFm_r : (F0.card : ℝ) ≤ (cFm.card : ℝ) := by exact_mod_cast hF0_le_cFm
    have hF0_bound : (F0.card : ℝ) ≤ qR ^ 2 - qR - 1 := by
      rw [hpD3_D, hpD3_D2] at hineqA_r
      have hfactA :
          ((qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 * qR) * qR ^ (D - 3) ≤
          (((cFm.card : ℝ) - (F0.card : ℝ)) * (qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1)) *
            qR ^ (D - 3) := by
        have hl : (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 * (qR * qR ^ (D - 3)) =
            ((qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 * qR) * qR ^ (D - 3) := by ring
        have hr1 : ((cFm.card : ℝ) - (F0.card : ℝ)) *
            (qR ^ 3 * qR ^ (D - 3) -
              ((r : ℝ) * (qR * qR ^ (D - 3)) - ((r : ℝ) - 1) * qR ^ (D - 3))) =
            (((cFm.card : ℝ) - (F0.card : ℝ)) * (qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1)) *
              qR ^ (D - 3) := by ring
        linarith
      have hineqA_div := le_of_mul_le_mul_right hfactA hpD3_pos
      have hcoef_le : qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1 ≤ (qR - 1) ^ 2 * (qR + 1) := by
        have hid : (qR - 1) ^ 2 * (qR + 1) - (qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1) =
            (qR - 1) * ((r : ℝ) - (qR + 2)) := by ring
        have hnn : 0 ≤ (qR - 1) * ((r : ℝ) - (qR + 2)) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hineqA_step :
          ((qR ^ 2 + qR + 1 - (F0.card : ℝ)) * qR) * (qR - 1) ^ 2 ≤
          (((cFm.card : ℝ) - (F0.card : ℝ)) * (qR + 1)) * (qR - 1) ^ 2 := by
        have hs := hineqA_div.trans (mul_le_mul_of_nonneg_left hcoef_le (by linarith))
        have hl : (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * (qR - 1) ^ 2 * qR =
            ((qR ^ 2 + qR + 1 - (F0.card : ℝ)) * qR) * (qR - 1) ^ 2 := by ring
        have hr1 : ((cFm.card : ℝ) - (F0.card : ℝ)) * ((qR - 1) ^ 2 * (qR + 1)) =
            (((cFm.card : ℝ) - (F0.card : ℝ)) * (qR + 1)) * (qR - 1) ^ 2 := by ring
        linarith
      have hqm1_sq_pos : 0 < (qR - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hineqA_lin := le_of_mul_le_mul_right hineqA_step hqm1_sq_pos
      have hineqA_sub :
          (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * qR ≤
          (qR ^ 2 + qR - 1 - (F0.card : ℝ)) * (qR + 1) :=
        hineqA_lin.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hid2 : (qR ^ 2 + qR - 1 - (F0.card : ℝ)) * (qR + 1) -
          (qR ^ 2 + qR + 1 - (F0.card : ℝ)) * qR =
          qR ^ 2 - qR - 1 - (F0.card : ℝ) := by ring
      linarith
    let rem0 := KS0 \ S
    have hunion_split2 : (Set.univ : Set (Polynomial.degreeLT F (D + 2))) =
        US ∪ (⋃ K ∈ rem0, ((K : Set _) \ US)) ∪ (⋃ K ∈ KS1, ((K : Set _) \ US)) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, true_iff,
        or_assoc]
      by_cases hxU : x ∈ US
      · exact Or.inl hxU
      · right
        have hxA : x ∈ ⋃ K ∈ kernelSet F D cFm, (K : Set _) := hcov_univ ▸ Set.mem_univ x
        obtain ⟨K, hKm, hxK⟩ := Set.mem_iUnion₂.mp hxA
        by_cases hCK : C ≤ K
        · left
          have hK_not : K ∉ S := fun hKS ↦ hxU (Set.mem_biUnion hKS hxK)
          exact ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hKm, hCK⟩, hK_not⟩, hxK, hxU⟩
        · right
          exact ⟨K, Finset.mem_filter.mpr ⟨hKm, hCK⟩, hxK, hxU⟩
    have hrem0_term : ∀ K ∈ rem0,
        (((K : Set _) \ US).ncard : ℝ) ≤ qR ^ D - qR ^ (D - 1) := by
      intro K hKr
      obtain ⟨hK0, hK_not⟩ := Finset.mem_sdiff.mp hKr
      have hKm := (Finset.mem_filter.mp hK0).1
      rw [hsdiff_card K hKm]
      have hov := overlap_ge_of_not_mem_maxSunflower hD2 hS_sub hS_dim hC_card hC_dim hC_pair
        hS_card (hS_eq_r.symm ▸ hr_m) hKm hK_not
      linarith
    have hrem0_card : (rem0.card : ℝ) = (F0.card : ℝ) - (r : ℝ) := by
      have hc : rem0.card = KS0.card - S.card := by
        dsimp [rem0]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub_KS0]
      rw [hc, Nat.cast_sub (Finset.card_le_card hS_sub_KS0), ← hF0_card, hS_eq_r]
    have hKS1_card : (KS1.card : ℝ) = (cFm.card : ℝ) - (F0.card : ℝ) := by
      have hc : KS1.card = cFm.card - F0.card := by omega
      rw [hc, Nat.cast_sub hF0_le_cFm]
    have hineqB_r : qR ^ (D + 2) ≤
        (US.ncard : ℝ) +
          ((F0.card : ℝ) - (r : ℝ)) * (qR ^ D - qR ^ (D - 1)) +
          ((cFm.card : ℝ) - (F0.card : ℝ)) *
            (qR ^ D - ((r : ℝ) * qR ^ (D - 2) - ((r : ℝ) - 1) * qR ^ (D - 3))) := by
      have h1 : (Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard ≤
          (US.ncard + (⋃ K ∈ rem0, ((K : Set _) \ US)).ncard) +
            (⋃ K ∈ KS1, ((K : Set _) \ US)).ncard := by
        conv_lhs => rw [hunion_split2]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      have h2 : (⋃ K ∈ rem0, ((K : Set _) \ US)).ncard ≤
          ∑ K ∈ rem0, ((K : Set _) \ US).ncard := ncard_biUnion_le_sum rem0 _
      have h3 : (⋃ K ∈ KS1, ((K : Set _) \ US)).ncard ≤
          ∑ K ∈ KS1, ((K : Set _) \ US).ncard := ncard_biUnion_le_sum KS1 _
      have hnat : (Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard ≤
          US.ncard + ∑ K ∈ rem0, ((K : Set _) \ US).ncard +
            ∑ K ∈ KS1, ((K : Set _) \ US).ncard := by omega
      have hreal : ((Set.univ : Set (Polynomial.degreeLT F (D + 2))).ncard : ℝ) ≤
          (US.ncard : ℝ) + (∑ K ∈ rem0, (((K : Set _) \ US).ncard : ℝ)) +
            (∑ K ∈ KS1, (((K : Set _) \ US).ncard : ℝ)) := by exact_mod_cast hnat
      rw [huniv_card] at hreal
      refine hreal.trans ?_
      have hs0 : ∑ K ∈ rem0, (((K : Set _) \ US).ncard : ℝ) ≤
          ((F0.card : ℝ) - (r : ℝ)) * (qR ^ D - qR ^ (D - 1)) := by
        calc ∑ K ∈ rem0, (((K : Set _) \ US).ncard : ℝ)
          _ ≤ ∑ _ ∈ rem0, (qR ^ D - qR ^ (D - 1)) := Finset.sum_le_sum hrem0_term
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hrem0_card]
      have hs1 : ∑ K ∈ KS1, (((K : Set _) \ US).ncard : ℝ) ≤
          ((cFm.card : ℝ) - (F0.card : ℝ)) *
            (qR ^ D - ((r : ℝ) * qR ^ (D - 2) - ((r : ℝ) - 1) * qR ^ (D - 3))) := by
        calc ∑ K ∈ KS1, (((K : Set _) \ US).ncard : ℝ)
          _ ≤ ∑ _ ∈ KS1, _ := Finset.sum_le_sum hKS1_term
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hKS1_card]
      linarith
    have hpD3_D1 : qR ^ (D - 1) = qR ^ 2 * qR ^ (D - 3) := by
      rw [← pow_add, show 2 + (D - 3) = D - 1 by omega]
    have hpD3_Dadd2 : qR ^ (D + 2) = qR ^ 5 * qR ^ (D - 3) := by
      rw [← pow_add, show 5 + (D - 3) = D + 2 by omega]
    have hUS_qR : (US.ncard : ℝ) = (r : ℝ) * qR ^ D - ((r : ℝ) - 1) * qR ^ (D - 2) := hUS_card
    rw [hUS_qR, hpD3_Dadd2, hpD3_D, hpD3_D1, hpD3_D2] at hineqB_r
    have hqR_ge2 : (2 : ℝ) ≤ qR := by
      change (2 : ℝ) ≤ (Fintype.card F : ℝ); exact_mod_cast hq2
    have hr_le_F0_r : (r : ℝ) ≤ (F0.card : ℝ) := by exact_mod_cast hr_le_F0
    have hfactB : qR ^ 5 * qR ^ (D - 3) ≤
        ((r : ℝ) * qR ^ 3 - ((r : ℝ) - 1) * qR +
          ((F0.card : ℝ) - (r : ℝ)) * (qR ^ 3 - qR ^ 2) +
          ((cFm.card : ℝ) - (F0.card : ℝ)) * (qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1)) *
          qR ^ (D - 3) := by
      have hidB : (r : ℝ) * (qR ^ 3 * qR ^ (D - 3)) - ((r : ℝ) - 1) * (qR * qR ^ (D - 3)) +
          ((F0.card : ℝ) - (r : ℝ)) * (qR ^ 3 * qR ^ (D - 3) - qR ^ 2 * qR ^ (D - 3)) +
          ((cFm.card : ℝ) - (F0.card : ℝ)) *
            (qR ^ 3 * qR ^ (D - 3) -
              ((r : ℝ) * (qR * qR ^ (D - 3)) - ((r : ℝ) - 1) * qR ^ (D - 3))) =
          ((r : ℝ) * qR ^ 3 - ((r : ℝ) - 1) * qR +
            ((F0.card : ℝ) - (r : ℝ)) * (qR ^ 3 - qR ^ 2) +
            ((cFm.card : ℝ) - (F0.card : ℝ)) * (qR ^ 3 - (r : ℝ) * qR + (r : ℝ) - 1)) *
            qR ^ (D - 3) := by ring
      linarith
    have hineqB_div := le_of_mul_le_mul_right hfactB hpD3_pos
    exact ineqB_contradiction hqR_ge2 hr_ge2_r hr_le_F0_r hF0_bound hle_R hineqB_div

end LargeSunflowerBound

end Papers.arxiv_2608_18818
