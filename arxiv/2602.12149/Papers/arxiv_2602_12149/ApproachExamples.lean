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

public import PaperLib.Topology.ApproachSpace.Preconvergence
public import PaperLib.Topology.Compactness.MooreSmithNet

/-!
# Section 2 Counterexamples and Net Convergence in Preconvergence Approach Spaces

This module formalizes the Section 2 remarks and counterexamples of Ateş, Mynard, and Sağıroğlu
(`arXiv:2602.12149`), together with net convergence in preconvergence approach spaces:

1. `not_isPrecentered_induced_counterexample`: the category of precentered preconvergence
   approach spaces is not closed under initial structures (`PreconvergenceApproachSpace.induced`),
   witnessed by a countable family of shifted precentered structures on `Unit`.
2. `adherenceDiagonal_not_isApproach_counterexample`: a non-diagonal convergence space on `ℕ`
   (Dolecki–Mynard Example VI.2.14) whose induced convergence approach space
   `PreconvergenceApproachSpace.ofLimitOp` has idempotent adherence—hence satisfies the
   adherence-diagonal inequality—yet fails the contour-diagonal axiom `IsApproach`.
3. `centered_adherence_zero_not_subset_coreflection_adherence`: a centered convergence approach
   space on `ℕ` in which the zero-adherence sublevel $A^{(0)}$ of $A = \mathbb{N} \setminus \{0\}$
   properly contains the adherence of $A$ in the $\mathbf{Conv}$-coreflection.
4. `preApproach_strict_adherence_sublevel_counterexample`: a pre-approach space on `ℕ` in which
   the $0$-thickening of $\{x \mid \mathrm{adh}\, A(x) < 1\}$ equals $A$, whereas
   $\{x \mid \mathrm{adh}\, A(x) \le 1\} = A \cup \{0\}$ is strictly larger.
5. `netApproach`: quantitative approach evaluation $\lambda(\mathcal{X})(x) :=
   \lambda(\mathcal{F}_{\mathcal{X}})(x)$ on Moore–Smith nets, with filter-refinement
   monotonicity, Kelley-subnet monotonicity, constant-net evaluation, and filter-net compatibility.

All results are proved under standard Lean axioms.

## Source correspondence

- `CapHyperforsubmissionArXiV.tex`, Section 2:
  - Remark on initial structures in $\mathbf{Cap}_c$: `unitShiftApproach`,
    `not_isPrecentered_induced_counterexample`.
  - Remark on non-pre-approach spaces satisfying the adherence-diagonal inequality:
    `dmNonDiagonalLimit`, `adherenceDiagonal_not_isApproach_counterexample`.
  - Example of $A^{(0)} \not\subseteq \mathrm{adh}_{c(\lambda)}(A)$ in a convergence approach
    space: `seqCenteredSpace`, `centered_adherence_zero_not_subset_coreflection_adherence`.
  - Example of $\{\mathrm{adh}\, A < 1\}^{(0)} \subsetneq \{\mathrm{adh}\, A \le 1\}$ in a
    pre-approach space: `freeZeroSpace`, `preApproach_strict_adherence_sublevel_counterexample`.
  - Remark `\label{rem:netsinCAP}` on net convergence: `netApproach`, `netApproach_def`,
    `netApproach_mono_netFilter`, `IsKelleySubnet.netApproach_le`, `netApproach_const`,
    `netApproach_filterNet`.
-/

public section

namespace Papers.arxiv_2602_12149

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal

section InitialNotPrecentered

/-- Shifted preconvergence approach structure $\lambda_i$ on `Unit` assigning `0` to `⊥` and
`(i : ℝ≥0∞)` to every proper filter (in particular `pure ()`). -/
@[instance_reducible]
noncomputable def unitShiftApproach (i : ℕ) : PreconvergenceApproachSpace Unit where
  approach F _ := by
    classical
    exact if F = ⊥ then 0 else (i : ℝ≥0∞)
  monotone_approach F G hFG _ := by
    classical
    dsimp only
    by_cases hF : F = ⊥
    · simp [hF]
    · by_cases hG : G = ⊥
      · exact False.elim (hF (le_bot_iff.mp (hG ▸ hFG)))
      · simp [hF, hG]

private lemma iSup_natCast_ennreal : (⨆ i : ℕ, (i : ℝ≥0∞)) = ⊤ := by
  refine le_antisymm le_top (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have hc0 : c.toReal < 0 := by simpa [hn0] using hn
    linarith [ENNReal.toReal_nonneg (a := c)]
  have hcn : c < (n : ℝ≥0∞) := by
    have hlt : ENNReal.ofReal c.toReal < ENNReal.ofReal (n : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hn_pos)).mpr hn
    rwa [ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_natCast] at hlt
  exact lt_of_lt_of_le hcn (le_iSup (fun k : ℕ ↦ (k : ℝ≥0∞)) n)

/-- Remark (Section 2, `CapHyperforsubmissionArXiV.tex`): each `(Unit, λ_i)` is precentered, yet
the initial preconvergence approach structure induced on `Unit` by the family of identity maps
into `(Unit, λ_i)` (`i : ℕ`) fails to be precentered. -/
theorem not_isPrecentered_induced_counterexample :
    (∀ i : ℕ, @PreconvergenceApproachSpace.IsPrecentered Unit (unitShiftApproach i)) ∧
      ¬ @PreconvergenceApproachSpace.IsPrecentered Unit
          (@PreconvergenceApproachSpace.induced ℕ Unit (fun _ ↦ Unit)
            unitShiftApproach (fun _ ↦ id)) := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
  · let _ := unitShiftApproach i
    refine ⟨fun () ↦ ?_⟩
    classical
    change (if (pure () : Filter Unit) = ⊥ then (0 : ℝ≥0∞) else (i : ℝ≥0∞)) < ⊤
    rw [ite_eq_right_iff.mpr fun hbot ↦ False.elim ((Filter.pure_neBot (a := ())).ne hbot)]
    exact ENNReal.natCast_lt_top i
  · have hlt := @PreconvergenceApproachSpace.IsPrecentered.approach_pure_lt_top Unit
      (@PreconvergenceApproachSpace.induced ℕ Unit (fun _ ↦ Unit)
        unitShiftApproach (fun _ ↦ id)) h ()
    rw [PreconvergenceApproachSpace.induced_approach] at hlt
    have heq :
        (⨆ i : ℕ, @approach Unit (unitShiftApproach i) (Filter.map id (pure ())) ()) =
          ⨆ i : ℕ, (i : ℝ≥0∞) := by
      refine iSup_congr fun i ↦ ?_
      classical
      change (if Filter.map id (pure ()) = (⊥ : Filter Unit) then (0 : ℝ≥0∞) else (i : ℝ≥0∞)) =
        (i : ℝ≥0∞)
      rw [Filter.map_id]
      exact ite_eq_right_iff.mpr fun hbot ↦ False.elim ((Filter.pure_neBot (a := ())).ne hbot)
    rw [heq, iSup_natCast_ennreal] at hlt
    exact lt_irrefl ⊤ hlt

end InitialNotPrecentered

section DyadicBlocks

private def dyadicOddBlock (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, m = 2 ^ n * (2 * k + 1)}

private lemma dyadicOddBlock_two_pow_inj :
    ∀ {m n k₁ k₂ : ℕ}, 2 ^ m * (2 * k₁ + 1) = 2 ^ n * (2 * k₂ + 1) → m = n
  | 0, 0, _, _, _ => rfl
  | 0, n + 1, k₁, k₂, h => by
    exfalso
    have h1 : 2 * k₁ + 1 = 2 * (2 ^ n * (2 * k₂ + 1)) := by
      calc
        2 * k₁ + 1 = 2 ^ 0 * (2 * k₁ + 1) := by ring
        _ = 2 ^ (n + 1) * (2 * k₂ + 1) := h
        _ = 2 * (2 ^ n * (2 * k₂ + 1)) := by ring
    omega
  | m + 1, 0, k₁, k₂, h => by
    exfalso
    have h1 : 2 * (2 ^ m * (2 * k₁ + 1)) = 2 * k₂ + 1 := by
      calc
        2 * (2 ^ m * (2 * k₁ + 1)) = 2 ^ (m + 1) * (2 * k₁ + 1) := by ring
        _ = 2 ^ 0 * (2 * k₂ + 1) := h
        _ = 2 * k₂ + 1 := by ring
    omega
  | m + 1, n + 1, k₁, k₂, h => by
    have h1 : 2 * (2 ^ m * (2 * k₁ + 1)) = 2 * (2 ^ n * (2 * k₂ + 1)) := by
      calc
        2 * (2 ^ m * (2 * k₁ + 1)) = 2 ^ (m + 1) * (2 * k₁ + 1) := by ring
        _ = 2 ^ (n + 1) * (2 * k₂ + 1) := h
        _ = 2 * (2 ^ n * (2 * k₂ + 1)) := by ring
    have h2 : 2 ^ m * (2 * k₁ + 1) = 2 ^ n * (2 * k₂ + 1) := by omega
    exact congrArg Nat.succ (dyadicOddBlock_two_pow_inj h2)

private lemma disjoint_dyadicOddBlock {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (dyadicOddBlock m) (dyadicOddBlock n) := by
  rw [Set.disjoint_left]
  rintro x ⟨k₁, rfl⟩ ⟨k₂, hx⟩
  exact hmn (dyadicOddBlock_two_pow_inj hx)

private lemma zero_notMem_dyadicOddBlock (n : ℕ) : (0 : ℕ) ∉ dyadicOddBlock n := by
  rintro ⟨k, h0⟩
  have hpos : 0 < 2 ^ n * (2 * k + 1) := Nat.mul_pos (Nat.two_pow_pos n) (by omega)
  omega

private lemma infinite_dyadicOddBlock (n : ℕ) : (dyadicOddBlock n).Infinite := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ n * (2 * k + 1)) := by
    intro k₁ k₂ hk
    have hcancel : 2 * k₁ + 1 = 2 * k₂ + 1 :=
      Nat.mul_left_cancel (Nat.two_pow_pos n) hk
    omega
  have hrange : Set.range (fun k : ℕ ↦ 2 ^ n * (2 * k + 1)) = dyadicOddBlock n := by
    ext m
    simp [dyadicOddBlock, eq_comm]
  rw [← hrange]
  exact Set.infinite_range_of_injective hinj

private lemma neBot_cofinite_inf_principal_dyadic (n : ℕ) :
    (Filter.cofinite ⊓ Filter.principal (dyadicOddBlock n)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  rw [Filter.mem_cofinite] at hS
  rcases ((infinite_dyadicOddBlock n).sdiff hS).nonempty with ⟨x, hxB, hxSc⟩
  exact ⟨x, not_not.mp hxSc, hxB⟩

private noncomputable def seqUltrafilter (n : ℕ) : Ultrafilter ℕ :=
  @Ultrafilter.of ℕ (Filter.cofinite ⊓ Filter.principal (dyadicOddBlock n))
    (neBot_cofinite_inf_principal_dyadic n)

private lemma seqUltrafilter_le_cofinite (n : ℕ) :
    (seqUltrafilter n : Filter ℕ) ≤ Filter.cofinite :=
  (@Ultrafilter.of_le ℕ _ (neBot_cofinite_inf_principal_dyadic n)).trans inf_le_left

private lemma dyadicOddBlock_mem_seqUltrafilter (n : ℕ) :
    dyadicOddBlock n ∈ seqUltrafilter n :=
  (@Ultrafilter.of_le ℕ _ (neBot_cofinite_inf_principal_dyadic n)).trans inf_le_right
    (Filter.mem_principal_self _)

private lemma seqUltrafilter_ne_pure (n x : ℕ) :
    (seqUltrafilter n : Filter ℕ) ≠ pure x := by
  intro h
  have hcof : ({x}ᶜ : Set ℕ) ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite, compl_compl]
    exact Set.finite_singleton x
  have hmem : ({x}ᶜ : Set ℕ) ∈ pure x := h ▸ seqUltrafilter_le_cofinite n hcof
  exact Filter.mem_pure.mp hmem rfl

private lemma seqUltrafilter_injective : Function.Injective seqUltrafilter := by
  intro m n hmn
  by_contra hne
  have hm : dyadicOddBlock m ∈ seqUltrafilter n := hmn ▸ dyadicOddBlock_mem_seqUltrafilter m
  have hn : dyadicOddBlock n ∈ seqUltrafilter n := dyadicOddBlock_mem_seqUltrafilter n
  obtain ⟨x, hxm, hxn⟩ := Filter.nonempty_of_mem (Filter.inter_mem hm hn)
  exact Set.disjoint_left.mp (disjoint_dyadicOddBlock hne) hxm hxn

private lemma filter_eq_ultrafilter_of_neBot_le {α : Type*} {F : Filter α} {U : Ultrafilter α}
    (hF : F ≠ ⊥) (hFU : F ≤ (U : Filter α)) : F = (U : Filter α) := by
  refine le_antisymm hFU fun S hSF ↦ by_contra fun hSU ↦ hF (Filter.empty_mem_iff_bot.mp ?_)
  have hSc : Sᶜ ∈ F := hFU (Ultrafilter.compl_mem_iff_notMem.mpr hSU)
  simpa using Filter.inter_mem hSF hSc

end DyadicBlocks

section CenteredAdherenceExample

/-- Convergence approach structure on `ℕ` assigning `0` to `⊥` and `pure x`, `1 / (n + 1)` to
`seqUltrafilter n` at `0`, and `⊤` otherwise. -/
@[instance_reducible]
noncomputable def seqCenteredSpace : PreconvergenceApproachSpace ℕ where
  approach F x := by
    classical
    exact if F = ⊥ then 0
      else if F = pure x then 0
      else if hx : x = 0 ∧ ∃ n : ℕ, F = (seqUltrafilter n : Filter ℕ) then
        (1 : ℝ≥0∞) / ((Classical.choose (α := ℕ) hx.2 : ℝ≥0∞) + 1)
      else ⊤
  monotone_approach F G hFG x := by
    classical
    dsimp only
    by_cases hF0 : F = ⊥
    · simp [hF0]
    · by_cases hFpure : F = pure x
      · simp [hFpure]
      · have hG0 : G ≠ ⊥ := fun hbot ↦ hF0 (le_bot_iff.mp (hbot ▸ hFG))
        have hGpure : G ≠ pure x := by
          intro hpure
          have hFle : F ≤ ((pure x : Ultrafilter ℕ) : Filter ℕ) := by
            rw [Ultrafilter.coe_pure, ← hpure]
            exact hFG
          have hFeq : F = ((pure x : Ultrafilter ℕ) : Filter ℕ) :=
            filter_eq_ultrafilter_of_neBot_le hF0 hFle
          rw [Ultrafilter.coe_pure] at hFeq
          exact hFpure hFeq
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hF0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hFpure h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hG0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hGpure h))]
        by_cases hFx : x = 0 ∧ ∃ n : ℕ, F = (seqUltrafilter n : Filter ℕ)
        · have hFn : F = (seqUltrafilter (Classical.choose (α := ℕ) hFx.2) : Filter ℕ) :=
            Classical.choose_spec hFx.2
          split_ifs with hGx
          · rcases hGx with ⟨_, hgex⟩
            have hGm : G = (seqUltrafilter (Classical.choose (α := ℕ) hgex) : Filter ℕ) :=
              Classical.choose_spec hgex
            have hUeq :
                (seqUltrafilter (Classical.choose (α := ℕ) hFx.2) : Filter ℕ) =
                  (seqUltrafilter (Classical.choose (α := ℕ) hgex) : Filter ℕ) :=
              filter_eq_ultrafilter_of_neBot_le (Ultrafilter.neBot _).ne
                (hFn ▸ hFG.trans (hGm ▸ le_rfl))
            have hnm : Classical.choose (α := ℕ) hFx.2 = Classical.choose (α := ℕ) hgex :=
              seqUltrafilter_injective (Ultrafilter.coe_injective hUeq)
            rw [hnm]
          · exact le_top
        · have hGx : ¬ (x = 0 ∧ ∃ n : ℕ, G = (seqUltrafilter n : Filter ℕ)) := by
            rintro ⟨hx0, hgex⟩
            have hGm : G = (seqUltrafilter (Classical.choose (α := ℕ) hgex) : Filter ℕ) :=
              Classical.choose_spec hgex
            have hFUm : F = (seqUltrafilter (Classical.choose (α := ℕ) hgex) : Filter ℕ) :=
              filter_eq_ultrafilter_of_neBot_le hF0 (hFG.trans (hGm ▸ le_rfl))
            exact hFx ⟨hx0, Classical.choose (α := ℕ) hgex, hFUm⟩
          split_ifs
          · exact le_rfl

private lemma isCentered_seqCenteredSpace :
    @PreconvergenceApproachSpace.IsCentered ℕ seqCenteredSpace := by
  let _ := seqCenteredSpace
  refine ⟨fun x ↦ ?_⟩
  classical
  change (if (pure x : Filter ℕ) = ⊥ then (0 : ℝ≥0∞)
    else if (pure x : Filter ℕ) = pure x then 0
    else _) = 0
  rw [ite_eq_right_iff.mpr fun hbot ↦ False.elim ((Filter.pure_neBot (a := x)).ne hbot)]
  simp

private lemma seqCenteredSpace_approach_ultrafilter (n : ℕ) :
    @approach ℕ seqCenteredSpace (seqUltrafilter n : Filter ℕ) 0 =
      (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := by
  classical
  have hneBot : (seqUltrafilter n : Filter ℕ) ≠ ⊥ := (Ultrafilter.neBot _).ne
  have hnePure : (seqUltrafilter n : Filter ℕ) ≠ pure 0 := seqUltrafilter_ne_pure n 0
  have hex : (0 : ℕ) = 0 ∧ ∃ m : ℕ, (seqUltrafilter n : Filter ℕ) = (seqUltrafilter m : Filter ℕ) :=
    ⟨rfl, n, rfl⟩
  change (if (seqUltrafilter n : Filter ℕ) = ⊥ then (0 : ℝ≥0∞)
    else if (seqUltrafilter n : Filter ℕ) = pure 0 then 0
    else if hx : (0 : ℕ) = 0 ∧ ∃ m : ℕ,
      (seqUltrafilter n : Filter ℕ) = (seqUltrafilter m : Filter ℕ) then
      (1 : ℝ≥0∞) / ((Classical.choose (α := ℕ) hx.2 : ℝ≥0∞) + 1)
    else ⊤) = (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hneBot h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hnePure h)]
  split_ifs
  have hm : Classical.choose (α := ℕ) hex.2 = n :=
    seqUltrafilter_injective (Ultrafilter.coe_injective (Classical.choose_spec hex.2)).symm
  rw [hm]

private lemma iInf_one_div_succ_eq_zero :
    (⨅ n : ℕ, (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) = 0 := by
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) zero_le
  by_cases hcTop : c = ⊤
  · subst hcTop
    have h0 : (1 : ℝ≥0∞) / ((0 : ℕ) + 1) < ⊤ := by simp
    exact lt_of_le_of_lt (iInf_le (fun k : ℕ ↦ (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) 0) h0
  · obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹.toReal
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      have hc0 : c⁻¹.toReal < 0 := by simpa [hn0] using hn
      linarith [ENNReal.toReal_nonneg (a := c⁻¹)]
    have hinv_lt : c⁻¹ < (n : ℝ≥0∞) + 1 := by
      have hof : ENNReal.ofReal c⁻¹.toReal < ENNReal.ofReal (n : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hn_pos)).mpr hn
      rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc.ne'), ENNReal.ofReal_natCast] at hof
      exact lt_of_lt_of_le hof le_self_add
    have hmul : (1 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1) * c := by
      calc
        (1 : ℝ≥0∞) = c⁻¹ * c := (ENNReal.inv_mul_cancel hc.ne' hcTop).symm
        _ < ((n : ℝ≥0∞) + 1) * c := (ENNReal.mul_lt_mul_left hc.ne' hcTop) hinv_lt
    have hmul' : (1 : ℝ≥0∞) < c * ((n : ℝ≥0∞) + 1) := by rwa [mul_comm] at hmul
    have hden_ne : (n : ℝ≥0∞) + 1 ≠ 0 := by simp
    have hden_top : (n : ℝ≥0∞) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
    have hterm : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < c :=
      (ENNReal.div_lt_iff (Or.inl hden_ne) (Or.inl hden_top)).mpr hmul'
    exact lt_of_le_of_lt (iInf_le (fun k : ℕ ↦ (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) n) hterm

/-- Example (Section 2, `CapHyperforsubmissionArXiV.tex`): in the centered convergence approach
space `seqCenteredSpace` on `ℕ`, for $A = \{0\}^c$ we have $\mathrm{adh}_\lambda A(0) = 0$
(so $0 \in A^{(0)}$), whereas $0 \notin \mathrm{adh}_{c(\lambda)}(A)$. -/
theorem centered_adherence_zero_not_subset_coreflection_adherence :
    let _ := seqCenteredSpace
    PreconvergenceApproachSpace.IsCentered ℕ ∧
      (0 : ℕ) ∉ FilterConvergence.adherence (PreconvergenceApproachSpace.coreflection ℕ)
        ({0} : Set ℕ)ᶜ ∧
      (⨅ (G : Filter ℕ) (_ : ({0} : Set ℕ)ᶜ ∈ G.grill), approach G (0 : ℕ)) = 0 := by
  let _ := seqCenteredSpace
  refine ⟨isCentered_seqCenteredSpace, ?_, ?_⟩
  · rintro ⟨G, hGgrill, hG0⟩
    rw [PreconvergenceApproachSpace.mem_coreflection_iff] at hG0
    have hGneBot : G ≠ ⊥ := by
      intro hbot
      subst hbot
      rcases hGgrill ∅ Filter.mem_bot with ⟨_, hmem, _⟩
      exact hmem
    have hGnePure : G ≠ pure 0 := by
      intro hpure
      subst hpure
      rcases hGgrill {0} (Filter.mem_pure.mpr rfl) with ⟨x, hx0, hxne⟩
      exact hxne hx0
    classical
    change (if G = ⊥ then (0 : ℝ≥0∞)
      else if G = pure 0 then 0
      else if hx : (0 : ℕ) = 0 ∧ ∃ n : ℕ, G = (seqUltrafilter n : Filter ℕ) then
        (1 : ℝ≥0∞) / ((Classical.choose (α := ℕ) hx.2 : ℝ≥0∞) + 1)
      else ⊤) = 0 at hG0
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hGneBot h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hGnePure h)] at hG0
    split_ifs at hG0 with hx
    · have hdiv : (1 : ℝ≥0∞) / ((Classical.choose (α := ℕ) hx.2 : ℝ≥0∞) + 1) ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.add_ne_top.mpr
          ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩⟩
      exact hdiv hG0
    · exact ENNReal.top_ne_zero hG0
  · refine le_antisymm ?_ zero_le
    rw [← iInf_one_div_succ_eq_zero]
    refine le_iInf fun n ↦ ?_
    have hAgrill : ({0} : Set ℕ)ᶜ ∈ (seqUltrafilter n : Filter ℕ).grill := by
      intro S hS
      have hinter : S ∩ dyadicOddBlock n ∈ seqUltrafilter n :=
        Filter.inter_mem hS (dyadicOddBlock_mem_seqUltrafilter n)
      obtain ⟨x, hxS, hxB⟩ := Filter.nonempty_of_mem hinter
      exact ⟨x, hxS, fun hx0 ↦ zero_notMem_dyadicOddBlock n (hx0 ▸ hxB)⟩
    calc
      (⨅ (G : Filter ℕ) (_ : ({0} : Set ℕ)ᶜ ∈ G.grill), approach G 0) ≤
          approach (seqUltrafilter n : Filter ℕ) 0 :=
        iInf₂_le (seqUltrafilter n : Filter ℕ) hAgrill
      _ = (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := seqCenteredSpace_approach_ultrafilter n

end CenteredAdherenceExample

section PreApproachSublevelExample

/-- Pre-approach structure on `ℕ` assigning `0` when `F ≤ pure x`, `1` when `x = 0` and
`F ≤ pure 0 ⊔ Filter.cofinite` (in particular for every free filter at `0`), and `⊤`
otherwise. -/
@[instance_reducible]
noncomputable def freeZeroSpace : PreconvergenceApproachSpace ℕ where
  approach F x := by
    classical
    exact if F ≤ pure x then 0
      else if x = 0 ∧ F ≤ pure 0 ⊔ Filter.cofinite then 1
      else ⊤
  monotone_approach F G hFG x := by
    classical
    dsimp only
    by_cases hF1 : F ≤ pure x
    · simp [hF1]
    · have hG1 : ¬ G ≤ pure x := fun hle ↦ hF1 (hFG.trans hle)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hG1 h)]
      by_cases hF2 : x = 0 ∧ F ≤ pure 0 ⊔ Filter.cofinite
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hF2)]
        split_ifs
        · exact le_rfl
        · exact le_top
      · have hG2 : ¬ (x = 0 ∧ G ≤ pure 0 ⊔ Filter.cofinite) :=
          fun hle ↦ hF2 ⟨hle.1, hFG.trans hle.2⟩
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF2 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hG2 h)]

private lemma isPreApproach_freeZeroSpace :
    @PreconvergenceApproachSpace.IsPreApproach ℕ freeZeroSpace := by
  let _ := freeZeroSpace
  refine @PreconvergenceApproachSpace.IsPreApproach.mk ℕ freeZeroSpace ⟨fun x ↦ ?_⟩ fun D x ↦ ?_
  · classical
    change (if (pure x : Filter ℕ) ≤ pure x then (0 : ℝ≥0∞) else _) = 0
    simp
  · classical
    refine le_antisymm ?_ (iSup₂_le fun F hFD ↦
      freeZeroSpace.monotone_approach (le_sSup hFD) x)
    change (if sSup D ≤ pure x then (0 : ℝ≥0∞)
      else if x = 0 ∧ sSup D ≤ pure 0 ⊔ Filter.cofinite then 1
      else ⊤) ≤ ⨆ F ∈ D, freeZeroSpace.approach F x
    split_ifs with h1 h2
    · exact zero_le
    · rcases h2 with ⟨rfl, hsup⟩
      have hnotAll : ¬ ∀ F ∈ D, F ≤ pure (0 : ℕ) := fun hall ↦ h1 (sSup_le hall)
      push Not at hnotAll
      obtain ⟨F₀, hF₀D, hF₀not⟩ := hnotAll
      have hF₀le : F₀ ≤ pure 0 ⊔ Filter.cofinite := (le_sSup hF₀D).trans hsup
      have hval : freeZeroSpace.approach F₀ 0 = 1 := by
        change (if F₀ ≤ pure 0 then (0 : ℝ≥0∞)
          else if (0 : ℕ) = 0 ∧ F₀ ≤ pure 0 ⊔ Filter.cofinite then 1
          else ⊤) = 1
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hF₀le⟩)]
      exact hval ▸ le_iSup₂_of_le F₀ hF₀D le_rfl
    · by_cases hx0 : x = 0
      · subst hx0
        have hnot2 : ¬ sSup D ≤ pure (0 : ℕ) ⊔ Filter.cofinite := fun hle ↦ h2 ⟨rfl, hle⟩
        have hnotAll : ¬ ∀ F ∈ D, F ≤ pure (0 : ℕ) ⊔ Filter.cofinite :=
          fun hall ↦ hnot2 (sSup_le hall)
        push Not at hnotAll
        obtain ⟨F₀, hF₀D, hF₀not2⟩ := hnotAll
        have hF₀not1 : ¬ F₀ ≤ pure (0 : ℕ) :=
          fun hle ↦ hF₀not2 (hle.trans le_sup_left)
        have hval : freeZeroSpace.approach F₀ 0 = ⊤ := by
          change (if F₀ ≤ pure 0 then (0 : ℝ≥0∞)
            else if (0 : ℕ) = 0 ∧ F₀ ≤ pure 0 ⊔ Filter.cofinite then 1
            else ⊤) = ⊤
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not1 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not2 h.2)]
        exact hval ▸ le_iSup₂_of_le F₀ hF₀D le_rfl
      · have hnotAll : ¬ ∀ F ∈ D, F ≤ pure x := fun hall ↦ h1 (sSup_le hall)
        push Not at hnotAll
        obtain ⟨F₀, hF₀D, hF₀not1⟩ := hnotAll
        have hval : freeZeroSpace.approach F₀ x = ⊤ := by
          change (if F₀ ≤ pure x then (0 : ℝ≥0∞)
            else if x = 0 ∧ F₀ ≤ pure 0 ⊔ Filter.cofinite then 1
            else ⊤) = ⊤
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not1 h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hx0 h.1)]
        exact hval ▸ le_iSup₂_of_le F₀ hF₀D le_rfl

private lemma not_finite_compl_singleton_zero : ¬ ({0} : Set ℕ)ᶜ.Finite := by
  intro hfin
  have hsub : dyadicOddBlock 0 ⊆ ({0} : Set ℕ)ᶜ :=
    fun _ hy hy0 ↦ zero_notMem_dyadicOddBlock 0 ((Set.mem_singleton_iff.mp hy0) ▸ hy)
  exact (infinite_dyadicOddBlock 0).mono hsub hfin

private lemma freeZeroSpace_adh_compl_zero_eq (x : ℕ) :
    (⨅ (G : Filter ℕ) (_ : ({0} : Set ℕ)ᶜ ∈ G.grill),
      @approach ℕ freeZeroSpace G x) = if x = 0 then 1 else 0 := by
  classical
  split_ifs with hx0
  · subst hx0
    refine le_antisymm ?_ ?_
    · have hcofGrill : ({0} : Set ℕ)ᶜ ∈ (Filter.cofinite : Filter ℕ).grill := by
        rw [Filter.mem_grill_iff_compl_notMem, Filter.mem_cofinite, compl_compl]
        exact not_finite_compl_singleton_zero
      have hcofVal : @approach ℕ freeZeroSpace Filter.cofinite 0 = 1 := by
        have hnotPure : ¬ (Filter.cofinite : Filter ℕ) ≤ pure 0 := by
          intro hle
          have h0 : ({0} : Set ℕ) ∈ (Filter.cofinite : Filter ℕ) :=
            hle (Filter.mem_pure.mpr rfl)
          rw [Filter.mem_cofinite] at h0
          exact not_finite_compl_singleton_zero h0
        change (if (Filter.cofinite : Filter ℕ) ≤ pure 0 then (0 : ℝ≥0∞)
          else if (0 : ℕ) = 0 ∧ (Filter.cofinite : Filter ℕ) ≤ pure 0 ⊔ Filter.cofinite then 1
          else ⊤) = 1
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotPure h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, le_sup_right⟩)]
      exact (iInf₂_le (Filter.cofinite : Filter ℕ) hcofGrill).trans hcofVal.le
    · refine le_iInf₂ fun G hGgrill ↦ ?_
      have hnotPure : ¬ G ≤ pure 0 := by
        intro hle
        rcases hGgrill {0} (hle (Filter.mem_pure.mpr rfl)) with ⟨y, hy0, hyne⟩
        exact hyne hy0
      change (1 : ℝ≥0∞) ≤ if G ≤ pure 0 then 0
        else if (0 : ℕ) = 0 ∧ G ≤ pure 0 ⊔ Filter.cofinite then 1
        else ⊤
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotPure h)]
      split_ifs
      · exact le_rfl
      · exact le_top
  · refine le_antisymm ?_ zero_le
    have hpureGrill : ({0} : Set ℕ)ᶜ ∈ (pure x : Filter ℕ).grill := by
      intro S hS
      exact ⟨x, Filter.mem_pure.mp hS, hx0⟩
    have hpureVal : @approach ℕ freeZeroSpace (pure x) x = 0 := by
      change (if (pure x : Filter ℕ) ≤ pure x then (0 : ℝ≥0∞) else _) = 0
      simp
    exact (iInf₂_le (pure x : Filter ℕ) hpureGrill).trans hpureVal.le

/-- Example (Section 2, `CapHyperforsubmissionArXiV.tex`): in the pre-approach space
`freeZeroSpace` on `ℕ`, for $A = \{0\}^c$ the strict sublevel $\{x \mid \mathrm{adh}\, A(x) < 1\}$
and its $0$-thickening both equal $A$, whereas $\{x \mid \mathrm{adh}\, A(x) \le 1\} = A \cup \{0\}$
is strictly larger. -/
theorem preApproach_strict_adherence_sublevel_counterexample :
    let _ := freeZeroSpace
    let A : Set ℕ := ({0} : Set ℕ)ᶜ
    let adhA : ℕ → ℝ≥0∞ := fun x ↦ ⨅ (G : Filter ℕ) (_ : A ∈ G.grill), approach G x
    let subLt : Set ℕ := {x : ℕ | adhA x < 1}
    PreconvergenceApproachSpace.IsPreApproach ℕ ∧
      subLt = A ∧
      {x : ℕ | (⨅ (G : Filter ℕ) (_ : subLt ∈ G.grill), approach G x) ≤ 0} = A ∧
      {x : ℕ | adhA x ≤ 1} = A ∪ {0} ∧
      subLt ⊂ {x : ℕ | adhA x ≤ 1} := by
  let _ := freeZeroSpace
  dsimp only
  have hsubLt : {x : ℕ | (⨅ (G : Filter ℕ) (_ : ({0} : Set ℕ)ᶜ ∈ G.grill), approach G x) < 1} =
      ({0} : Set ℕ)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, freeZeroSpace_adh_compl_zero_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    split_ifs with hx0 <;> simp [hx0]
  have hsubLe : {x : ℕ | (⨅ (G : Filter ℕ) (_ : ({0} : Set ℕ)ᶜ ∈ G.grill), approach G x) ≤ 1} =
      ({0} : Set ℕ)ᶜ ∪ {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, freeZeroSpace_adh_compl_zero_eq, Set.mem_union,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    split_ifs with hx0 <;> simp [hx0]
  refine ⟨isPreApproach_freeZeroSpace, hsubLt, ?_, hsubLe, ?_⟩
  · rw [hsubLt]
    ext x
    simp only [Set.mem_ofPred_eq, freeZeroSpace_adh_compl_zero_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    split_ifs with hx0 <;> simp [hx0]
  · rw [hsubLt, hsubLe]
    refine ⟨Set.subset_union_left, fun hsub ↦ ?_⟩
    exact hsub (Or.inr rfl) rfl

end PreApproachSublevelExample

section NetConvergenceRemark

/-- Quantitative approach evaluation
$\lambda(\mathcal{X})(x) := \lambda(\mathcal{F}_{\mathcal{X}})(x)$ of a Moore–Smith net
`x : D → X` indexed by `(D, r)` in a preconvergence approach space `X`
(Remark `\label{rem:netsinCAP}`). -/
@[expose]
noncomputable def netApproach {D : Type*} {X : Type*} [PreconvergenceApproachSpace X]
    (r : D → D → Prop) (x : D → X) (a : X) : ℝ≥0∞ :=
  PreconvergenceApproachSpace.approach (netFilter r x) a

/-- Definitional unfolding of `netApproach`. -/
lemma netApproach_def {D : Type*} {X : Type*} [PreconvergenceApproachSpace X]
    (r : D → D → Prop) (x : D → X) (a : X) :
    netApproach r x a = PreconvergenceApproachSpace.approach (netFilter r x) a :=
  rfl

/-- Finer net filters yield smaller-or-equal net convergence distances. -/
lemma netApproach_mono_netFilter {D₁ D₂ X : Type*} [PreconvergenceApproachSpace X]
    {r₁ : D₁ → D₁ → Prop} {r₂ : D₂ → D₂ → Prop} {x₁ : D₁ → X} {x₂ : D₂ → X}
    (h : netFilter r₁ x₁ ≤ netFilter r₂ x₂) (a : X) :
    netApproach r₁ x₁ a ≤ netApproach r₂ x₂ a :=
  PreconvergenceApproachSpace.approach_le_approach h a

/-- A Kelley subnet has smaller-or-equal convergence distance than the ambient net. -/
lemma IsKelleySubnet.netApproach_le {B D X : Type*} [PreconvergenceApproachSpace X]
    {rB : B → B → Prop} {rD : D → D → Prop} {y : B → X} {x : D → X}
    (hrD : IsDirectedRel rD) (hsub : IsKelleySubnet rB y rD x) (a : X) :
    netApproach rB y a ≤ netApproach rD x a :=
  netApproach_mono_netFilter (hsub.netFilter_le hrD) a

/-- In a centered preconvergence approach space, a constant net has zero convergence distance at
its value. -/
@[simp]
lemma netApproach_const {D X : Type*} [PreconvergenceApproachSpace X]
    [PreconvergenceApproachSpace.IsCentered X]
    (r : D → D → Prop) (a : X) :
    netApproach r (fun _ : D ↦ a) a = 0 := by
  have hle : netFilter r (fun _ : D ↦ a) ≤ pure a := by
    intro s hs
    rw [netFilter_def, Filter.mem_map]
    exact Filter.univ_mem' fun _ ↦ Filter.mem_pure.mp hs
  exact PreconvergenceApproachSpace.approach_eq_zero_of_le_pure hle

/-- Evaluation of `netApproach` on the canonical Moore–Smith net `filterNet F` of a proper
filter `F` recovers `PreconvergenceApproachSpace.approach F`. -/
@[simp]
lemma netApproach_filterNet {X : Type*} [PreconvergenceApproachSpace X]
    (F : Filter X) [F.NeBot] (a : X) :
    netApproach (filterNetRel F) (filterNet F) a = PreconvergenceApproachSpace.approach F a := by
  rw [netApproach_def, netFilter_filterNet]

end NetConvergenceRemark

section AdherenceDiagonalExample

private def oddNaturals : Set ℕ :=
  {m : ℕ | ∃ n : ℕ, m = 2 * n + 1}

private def evenDyadicSupport : Set ℕ :=
  ⋃ n : ℕ, dyadicOddBlock (2 * n + 1) ∪ dyadicOddBlock (2 * n + 2)

private def allEvenColumn : Set ℕ :=
  ⋃ n : ℕ, dyadicOddBlock (2 * n + 1)

private lemma infinite_oddNaturals : oddNaturals.Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
    intro k₁ k₂ h
    dsimp only at h
    omega
  have hrange : Set.range (fun n : ℕ ↦ 2 * n + 1) = oddNaturals := by
    ext m
    simp only [oddNaturals, Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩
  rw [← hrange]
  exact Set.infinite_range_of_injective hinj

private lemma neBot_cofinite_inf_principal_odd :
    (Filter.cofinite ⊓ Filter.principal oddNaturals).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  rw [Filter.mem_cofinite] at hS
  rcases (infinite_oddNaturals.sdiff hS).nonempty with ⟨x, hxO, hxSc⟩
  exact ⟨x, not_not.mp hxSc, hxO⟩

private noncomputable def oddUltrafilter : Ultrafilter ℕ :=
  @Ultrafilter.of ℕ (Filter.cofinite ⊓ Filter.principal oddNaturals)
    neBot_cofinite_inf_principal_odd

private lemma oddUltrafilter_le_cofinite :
    (oddUltrafilter : Filter ℕ) ≤ Filter.cofinite :=
  (@Ultrafilter.of_le ℕ _ neBot_cofinite_inf_principal_odd).trans inf_le_left

private lemma oddNaturals_mem_oddUltrafilter : oddNaturals ∈ oddUltrafilter :=
  (@Ultrafilter.of_le ℕ _ neBot_cofinite_inf_principal_odd).trans inf_le_right
    (Filter.mem_principal_self _)

private lemma disjoint_oddNaturals_dyadicSucc (n : ℕ) :
    Disjoint oddNaturals (dyadicOddBlock (n + 1)) := by
  rw [Set.disjoint_left]
  rintro x ⟨k₁, rfl⟩ ⟨k₂, hx⟩
  have heven : 2 * k₁ + 1 = 2 * (2 ^ n * (2 * k₂ + 1)) := by
    calc
      2 * k₁ + 1 = 2 ^ (n + 1) * (2 * k₂ + 1) := hx
      _ = 2 * (2 ^ n * (2 * k₂ + 1)) := by ring
  omega

private lemma zero_notMem_evenDyadicSupport : (0 : ℕ) ∉ evenDyadicSupport := by
  rw [evenDyadicSupport, Set.mem_iUnion]
  rintro ⟨n, hmem | hmem⟩
  · exact zero_notMem_dyadicOddBlock (2 * n + 1) hmem
  · exact zero_notMem_dyadicOddBlock (2 * n + 2) hmem

private lemma disjoint_oddNaturals_evenDyadicSupport :
    Disjoint oddNaturals evenDyadicSupport := by
  rw [Set.disjoint_left]
  intro x hxO hxE
  rw [evenDyadicSupport, Set.mem_iUnion] at hxE
  rcases hxE with ⟨n, hmem | hmem⟩
  · exact Set.disjoint_left.mp (disjoint_oddNaturals_dyadicSucc (2 * n)) hxO hmem
  · exact Set.disjoint_left.mp (disjoint_oddNaturals_dyadicSucc (2 * n + 1)) hxO hmem

/-- Dolecki–Mynard non-diagonal Choquet convergence space on `ℕ`: `0` receives `pure 0`,
`oddUltrafilter`, and every ultrafilter supported on `evenDyadicSupport` outside all column
ultrafilters `seqUltrafilter (2 * n + 1)` and `seqUltrafilter (2 * n + 2)`; each odd integer
`2 * n + 1` receives
`pure (2 * n + 1) ⊔ seqUltrafilter (2 * n + 1) ⊔ seqUltrafilter (2 * n + 2)`;
and nonzero even integers receive only their principal filter. -/
noncomputable def dmNonDiagonalLimit (F : Filter ℕ) : Set ℕ :=
  {x : ℕ |
    (x = 0 ∧ (F ≤ pure 0 ∨ F ≤ (oddUltrafilter : Filter ℕ) ∨
      ∃ W : Ultrafilter ℕ, evenDyadicSupport ∈ W ∧
        (∀ n : ℕ, W ≠ seqUltrafilter (2 * n + 1) ∧ W ≠ seqUltrafilter (2 * n + 2)) ∧
        F ≤ (W : Filter ℕ))) ∨
    (∃ n : ℕ, x = 2 * n + 1 ∧
      F ≤ pure (2 * n + 1) ⊔ (seqUltrafilter (2 * n + 1) : Filter ℕ) ⊔
        (seqUltrafilter (2 * n + 2) : Filter ℕ)) ∨
    ((∃ m : ℕ, x = 2 * (m + 1)) ∧ F ≤ pure x)}

/-- `dmNonDiagonalLimit` is a filter preconvergence operator on `ℕ`. -/
lemma isPreconvergence_dmNonDiagonalLimit :
    FilterConvergence.IsPreconvergence dmNonDiagonalLimit := by
  intro F G hFG x hx
  rcases hx with ⟨hx0, h0 | hU | ⟨W, hWE, hWne, hFW⟩⟩ | ⟨n, hxn, hle⟩ | ⟨hxeven, hle⟩
  · exact Or.inl ⟨hx0, Or.inl (hFG.trans h0)⟩
  · exact Or.inl ⟨hx0, Or.inr (Or.inl (hFG.trans hU))⟩
  · exact Or.inl ⟨hx0, Or.inr (Or.inr ⟨W, hWE, hWne, hFG.trans hFW⟩)⟩
  · exact Or.inr (Or.inl ⟨n, hxn, hFG.trans hle⟩)
  · exact Or.inr (Or.inr ⟨hxeven, hFG.trans hle⟩)

private lemma dmNonDiagonalLimit_mem_adherence_iff (A : Set ℕ) (x : ℕ) :
    x ∈ FilterConvergence.adherence dmNonDiagonalLimit A ↔
      x ∈ A ∨
      (x = 0 ∧ (A ∈ (oddUltrafilter : Filter ℕ) ∨
        ∃ W : Ultrafilter ℕ, evenDyadicSupport ∈ W ∧
          (∀ n : ℕ, W ≠ seqUltrafilter (2 * n + 1) ∧ W ≠ seqUltrafilter (2 * n + 2)) ∧
          A ∈ (W : Filter ℕ))) ∨
      (∃ n : ℕ, x = 2 * n + 1 ∧
        (A ∈ (seqUltrafilter (2 * n + 1) : Filter ℕ) ∨
          A ∈ (seqUltrafilter (2 * n + 2) : Filter ℕ))) := by
  constructor
  · rintro ⟨F, hAF, hxF⟩
    rcases hxF with ⟨rfl, h0 | hU | ⟨W, hWE, hWne, hFW⟩⟩ | ⟨n, rfl, hle⟩ | ⟨_, hle⟩
    · have hAgrill : A ∈ Filter.grill (pure (0 : ℕ)) := Filter.grill_mono_filter h0 hAF
      rcases hAgrill {0} (Filter.mem_pure.mpr rfl) with ⟨y, hy0, hyA⟩
      exact Or.inl (Set.mem_singleton_iff.mp hy0 ▸ hyA)
    · have hAgrill : A ∈ (oddUltrafilter : Filter ℕ).grill := Filter.grill_mono_filter hU hAF
      rw [Filter.mem_grill_iff_compl_notMem] at hAgrill
      exact Or.inr (Or.inl ⟨rfl, Or.inl (Ultrafilter.compl_notMem_iff.mp hAgrill)⟩)
    · have hAgrill : A ∈ (W : Filter ℕ).grill := Filter.grill_mono_filter hFW hAF
      rw [Filter.mem_grill_iff_compl_notMem] at hAgrill
      exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨W, hWE, hWne, Ultrafilter.compl_notMem_iff.mp hAgrill⟩⟩)
    · have hAgrill :
        A ∈ (pure (2 * n + 1) ⊔ (seqUltrafilter (2 * n + 1) : Filter ℕ) ⊔
          (seqUltrafilter (2 * n + 2) : Filter ℕ)).grill :=
        Filter.grill_mono_filter hle hAF
      rw [Filter.mem_grill_iff_compl_notMem, Filter.mem_sup, Filter.mem_sup] at hAgrill
      by_cases hodd : 2 * n + 1 ∈ A
      · exact Or.inl hodd
      · by_cases hV1 : A ∈ (seqUltrafilter (2 * n + 1) : Filter ℕ)
        · exact Or.inr (Or.inr ⟨n, rfl, Or.inl hV1⟩)
        · right
          right
          refine ⟨n, rfl, Or.inr ?_⟩
          have hnotV2 : Aᶜ ∉ (seqUltrafilter (2 * n + 2) : Filter ℕ) := fun hV2 ↦
            hAgrill ⟨⟨Filter.mem_pure.mpr hodd,
              not_not.mp (Ultrafilter.compl_notMem_iff.not.mpr hV1)⟩, hV2⟩
          exact Ultrafilter.compl_notMem_iff.mp hnotV2
    · have hAgrill : A ∈ Filter.grill (pure x) := Filter.grill_mono_filter hle hAF
      rcases hAgrill {x} (Filter.mem_pure.mpr rfl) with ⟨y, hyx, hyA⟩
      exact Or.inl (Set.mem_singleton_iff.mp hyx ▸ hyA)
  · rintro (hxA | ⟨rfl, hAU | ⟨W, hWE, hWne, hAW⟩⟩ | ⟨n, rfl, hAV1 | hAV2⟩)
    · refine ⟨pure x, fun S hS ↦ ⟨x, Filter.mem_pure.mp hS, hxA⟩, ?_⟩
      obtain h0 | ⟨m, hm⟩ | ⟨m, hm⟩ :
          x = 0 ∨ (∃ m : ℕ, x = 2 * m + 1) ∨ (∃ m : ℕ, x = 2 * (m + 1)) := by
        rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
        · cases k with
          | zero => exact Or.inl (by omega)
          | succ m => exact Or.inr (Or.inr ⟨m, by omega⟩)
        · exact Or.inr (Or.inl ⟨k, hk⟩)
      · subst h0
        exact Or.inl ⟨rfl, Or.inl le_rfl⟩
      · subst hm
        exact Or.inr (Or.inl ⟨m, rfl, le_sup_left.trans le_sup_left⟩)
      · exact Or.inr (Or.inr ⟨⟨m, hm⟩, le_rfl⟩)
    · refine ⟨(oddUltrafilter : Filter ℕ),
        fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hAU),
        Or.inl ⟨rfl, Or.inr (Or.inl le_rfl)⟩⟩
    · refine ⟨(W : Filter ℕ), fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hAW),
        Or.inl ⟨rfl, Or.inr (Or.inr ⟨W, hWE, hWne, le_rfl⟩)⟩⟩
    · refine ⟨(seqUltrafilter (2 * n + 1) : Filter ℕ),
        fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hAV1),
        Or.inr (Or.inl ⟨n, rfl, le_sup_right.trans le_sup_left⟩)⟩
    · refine ⟨(seqUltrafilter (2 * n + 2) : Filter ℕ),
        fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hAV2),
        Or.inr (Or.inl ⟨n, rfl, le_sup_right⟩)⟩

private lemma exists_ultrafilter_of_infinite_column_supports {A : Set ℕ}
    (hinf : ({n : ℕ | A ∈ (seqUltrafilter (2 * n + 1) : Filter ℕ) ∨
      A ∈ (seqUltrafilter (2 * n + 2) : Filter ℕ)}).Infinite) :
    ∃ W : Ultrafilter ℕ, evenDyadicSupport ∈ W ∧
      (∀ n : ℕ, W ≠ seqUltrafilter (2 * n + 1) ∧ W ≠ seqUltrafilter (2 * n + 2)) ∧
      A ∈ (W : Filter ℕ) := by
  classical
  let colCompl (n : ℕ) : Set ℕ := (dyadicOddBlock (2 * n + 1) ∪ dyadicOddBlock (2 * n + 2))ᶜ
  let gen : Set (Set ℕ) := insert (A ∩ evenDyadicSupport) (Set.range colCompl)
  have hgen : (Filter.generate gen).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro s hs hfin
    let idx (S : Set ℕ) : ℕ :=
      if h : ∃ n : ℕ, S = colCompl n then Classical.choose (α := ℕ) h else 0
    have hidx_spec : ∀ {S : Set ℕ}, (∃ n : ℕ, S = colCompl n) → S = colCompl (idx S) := by
      intro S hex
      dsimp only [idx]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    let F_idx : Finset ℕ := hfin.toFinset.image idx
    obtain ⟨n₀, hn₀_mem, hn₀_not⟩ :=
      (hinf.sdiff (Finset.finite_toSet F_idx)).nonempty
    have hex_z : ∃ z : ℕ, z ∈ A ∩ (dyadicOddBlock (2 * n₀ + 1) ∪ dyadicOddBlock (2 * n₀ + 2)) := by
      rcases hn₀_mem with hV1 | hV2
      · obtain ⟨z, hzA, hzB⟩ := Filter.nonempty_of_mem
          (Filter.inter_mem hV1 (dyadicOddBlock_mem_seqUltrafilter (2 * n₀ + 1)))
        exact ⟨z, hzA, Or.inl hzB⟩
      · obtain ⟨z, hzA, hzB⟩ := Filter.nonempty_of_mem
          (Filter.inter_mem hV2 (dyadicOddBlock_mem_seqUltrafilter (2 * n₀ + 2)))
        exact ⟨z, hzA, Or.inr hzB⟩
    rcases hex_z with ⟨z, hzA, hzB⟩
    refine ⟨z, Set.mem_sInter.mpr fun S hSs ↦ ?_⟩
    rcases hs hSs with rfl | ⟨n, rfl⟩
    · refine ⟨hzA, ?_⟩
      rw [evenDyadicSupport, Set.mem_iUnion]
      exact ⟨n₀, hzB⟩
    · have hex : ∃ m : ℕ, colCompl n = colCompl m := ⟨n, rfl⟩
      rw [hidx_spec hex]
      have hne : idx (colCompl n) ≠ n₀ := fun heq ↦
        hn₀_not (heq ▸ Finset.mem_image_of_mem idx ((hfin.mem_toFinset).mpr hSs))
      intro hmem_union
      rcases hzB with hz1 | hz2 <;> rcases hmem_union with hw1 | hw2
      · exact Set.disjoint_left.mp
          (disjoint_dyadicOddBlock (by omega : 2 * idx (colCompl n) + 1 ≠ 2 * n₀ + 1)) hw1 hz1
      · exact Set.disjoint_left.mp
          (disjoint_dyadicOddBlock (by omega : 2 * idx (colCompl n) + 2 ≠ 2 * n₀ + 1)) hw2 hz1
      · exact Set.disjoint_left.mp
          (disjoint_dyadicOddBlock (by omega : 2 * idx (colCompl n) + 1 ≠ 2 * n₀ + 2)) hw1 hz2
      · exact Set.disjoint_left.mp
          (disjoint_dyadicOddBlock (by omega : 2 * idx (colCompl n) + 2 ≠ 2 * n₀ + 2)) hw2 hz2
  let W : Ultrafilter ℕ := @Ultrafilter.of ℕ (Filter.generate gen) hgen
  have hWle : (W : Filter ℕ) ≤ Filter.generate gen := @Ultrafilter.of_le ℕ _ hgen
  have hAE : A ∩ evenDyadicSupport ∈ W :=
    hWle (Filter.mem_generate_of_mem (Set.mem_insert _ _))
  refine ⟨W, Filter.mem_of_superset hAE Set.inter_subset_right, fun n ↦ ⟨?_, ?_⟩,
    Filter.mem_of_superset hAE Set.inter_subset_left⟩
  · intro hW1
    have hcomp : colCompl n ∈ W :=
      hWle (Filter.mem_generate_of_mem (Set.mem_insert_of_mem _ ⟨n, rfl⟩))
    have hb1 : dyadicOddBlock (2 * n + 1) ∈ W := hW1 ▸ dyadicOddBlock_mem_seqUltrafilter (2 * n + 1)
    obtain ⟨y, hyc, hyb⟩ := Filter.nonempty_of_mem (Filter.inter_mem hcomp hb1)
    exact hyc (Or.inl hyb)
  · intro hW2
    have hcomp : colCompl n ∈ W :=
      hWle (Filter.mem_generate_of_mem (Set.mem_insert_of_mem _ ⟨n, rfl⟩))
    have hb2 : dyadicOddBlock (2 * n + 2) ∈ W := hW2 ▸ dyadicOddBlock_mem_seqUltrafilter (2 * n + 2)
    obtain ⟨y, hyc, hyb⟩ := Filter.nonempty_of_mem (Filter.inter_mem hcomp hb2)
    exact hyc (Or.inr hyb)

private lemma dmNonDiagonalLimit_adherence_idem (A : Set ℕ) :
    FilterConvergence.adherence dmNonDiagonalLimit
      (FilterConvergence.adherence dmNonDiagonalLimit A) =
      FilterConvergence.adherence dmNonDiagonalLimit A := by
  have heven_block : ∀ k : ℕ,
      (FilterConvergence.adherence dmNonDiagonalLimit A ∈ (seqUltrafilter (k + 1) : Filter ℕ)) ↔
        (A ∈ (seqUltrafilter (k + 1) : Filter ℕ)) := by
    intro k
    constructor
    · intro hadh
      have hinter :
          FilterConvergence.adherence dmNonDiagonalLimit A ∩ dyadicOddBlock (k + 1) ∈
            seqUltrafilter (k + 1) :=
        Filter.inter_mem hadh (dyadicOddBlock_mem_seqUltrafilter (k + 1))
      refine Filter.mem_of_superset hinter ?_
      rintro y ⟨hyadh, hyB⟩
      rw [dmNonDiagonalLimit_mem_adherence_iff] at hyadh
      rcases hyadh with hyA | ⟨rfl, _⟩ | ⟨m, rfl, _⟩
      · exact hyA
      · exact False.elim (zero_notMem_dyadicOddBlock (k + 1) hyB)
      · exact False.elim (Set.disjoint_left.mp (disjoint_oddNaturals_dyadicSucc k) ⟨m, rfl⟩ hyB)
    · intro hA
      refine Filter.mem_of_superset hA fun y hyA ↦ ?_
      rw [dmNonDiagonalLimit_mem_adherence_iff]
      exact Or.inl hyA
  ext x
  rw [dmNonDiagonalLimit_mem_adherence_iff, dmNonDiagonalLimit_mem_adherence_iff]
  constructor
  · rintro (hxadh | ⟨rfl, hadhU | ⟨W, hWE, hWne, hadhW⟩⟩ | ⟨n, rfl, hadhV1 | hadhV2⟩)
    · exact hxadh
    · by_cases hAU : A ∈ (oddUltrafilter : Filter ℕ)
      · exact Or.inr (Or.inl ⟨rfl, Or.inl hAU⟩)
      · have hAcU : Aᶜ ∈ (oddUltrafilter : Filter ℕ) :=
          Ultrafilter.compl_mem_iff_notMem.mpr hAU
        have hdiffU :
            (FilterConvergence.adherence dmNonDiagonalLimit A \ A) ∩ oddNaturals ∈
              oddUltrafilter :=
          Filter.inter_mem (Filter.inter_mem hadhU hAcU) oddNaturals_mem_oddUltrafilter
        have hdiffInf :
            ((FilterConvergence.adherence dmNonDiagonalLimit A \ A) ∩ oddNaturals).Infinite := by
          intro hfin
          have hcomp :
              ((FilterConvergence.adherence dmNonDiagonalLimit A \ A) ∩ oddNaturals)ᶜ ∈
                (oddUltrafilter : Filter ℕ) :=
            oddUltrafilter_le_cofinite (Filter.mem_cofinite.mpr (by simpa using hfin))
          obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hdiffU hcomp)
          exact hy2 hy1
        let supp : Set ℕ :=
          {n : ℕ | A ∈ (seqUltrafilter (2 * n + 1) : Filter ℕ) ∨
            A ∈ (seqUltrafilter (2 * n + 2) : Filter ℕ)}
        have hsub :
            (FilterConvergence.adherence dmNonDiagonalLimit A \ A) ∩ oddNaturals ⊆
              (fun n : ℕ ↦ 2 * n + 1) '' supp := by
          rintro y ⟨⟨hyadh, hyNotA⟩, ⟨n, rfl⟩⟩
          rw [dmNonDiagonalLimit_mem_adherence_iff] at hyadh
          rcases hyadh with hyA | ⟨h0, _⟩ | ⟨m, hm, hV⟩
          · exact False.elim (hyNotA hyA)
          · omega
          · have hmn : m = n := by omega
            subst hmn
            exact ⟨m, hV, rfl⟩
        have hsuppInf : supp.Infinite := by
          have himgInf : ((fun n : ℕ ↦ 2 * n + 1) '' supp).Infinite := hdiffInf.mono hsub
          exact himgInf.of_image _
        obtain ⟨W, hWE, hWne, hAW⟩ := exists_ultrafilter_of_infinite_column_supports hsuppInf
        exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨W, hWE, hWne, hAW⟩⟩)
    · have hinter :
          FilterConvergence.adherence dmNonDiagonalLimit A ∩ evenDyadicSupport ∈ W :=
        Filter.inter_mem hadhW hWE
      have hAW : A ∈ (W : Filter ℕ) := by
        refine Filter.mem_of_superset hinter ?_
        rintro y ⟨hyadh, hyE⟩
        rw [dmNonDiagonalLimit_mem_adherence_iff] at hyadh
        rcases hyadh with hyA | ⟨rfl, _⟩ | ⟨m, rfl, _⟩
        · exact hyA
        · exact False.elim (zero_notMem_evenDyadicSupport hyE)
        · exact False.elim
            (Set.disjoint_left.mp disjoint_oddNaturals_evenDyadicSupport ⟨m, rfl⟩ hyE)
      exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨W, hWE, hWne, hAW⟩⟩)
    · exact Or.inr (Or.inr ⟨n, rfl, Or.inl ((heven_block (2 * n)).mp hadhV1)⟩)
    · exact Or.inr (Or.inr ⟨n, rfl, Or.inr ((heven_block (2 * n + 1)).mp hadhV2)⟩)
  · rintro (hxA | ⟨rfl, hAU | ⟨W, hWE, hWne, hAW⟩⟩ | ⟨n, rfl, hAV1 | hAV2⟩)
    · exact Or.inl (Or.inl hxA)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, Or.inl hAU⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, Or.inr ⟨W, hWE, hWne, hAW⟩⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨n, rfl, Or.inl hAV1⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨n, rfl, Or.inr hAV2⟩))

private lemma ofLimitOp_approach_iInf_grill_eq {X : Type*} (L : Filter X → Set X)
    (hL : FilterConvergence.IsPreconvergence L) (B : Set X) (x : X) :
    (⨅ (G : Filter X) (_ : B ∈ G.grill),
      @approach X (PreconvergenceApproachSpace.ofLimitOp X L hL) G x) =
      by classical exact if x ∈ FilterConvergence.adherence L B then 0 else ⊤ := by
  classical
  split_ifs with hx
  · rcases hx with ⟨G, hBG, hxG⟩
    refine le_antisymm ?_ zero_le
    have h0 : @approach X (PreconvergenceApproachSpace.ofLimitOp X L hL) G x = 0 := by
      rw [PreconvergenceApproachSpace.ofLimitOp_approach]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hxG)
    exact (iInf₂_le G hBG).trans h0.le
  · refine le_antisymm le_top (le_iInf₂ fun G hBG ↦ ?_)
    have hxnotG : x ∉ L G := fun hxG ↦ hx ⟨G, hBG, hxG⟩
    rw [PreconvergenceApproachSpace.ofLimitOp_approach]
    exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hxnotG h)).ge

/-- Remark (Section 2, `CapHyperforsubmissionArXiV.tex`): the convergence approach space
`ofLimitOp ℕ dmNonDiagonalLimit` satisfies the adherence-diagonal inequality
$\mathrm{adh}_\lambda A \le \mathrm{adh}_\lambda A^{(\varepsilon)} + \varepsilon$ for every
$A \subseteq \mathbb{N}$ and $\varepsilon \in [0, \infty]$, yet fails the contour-diagonal
axiom `PreconvergenceApproachSpace.IsApproach`. -/
theorem adherenceDiagonal_not_isApproach_counterexample :
    let _ := PreconvergenceApproachSpace.ofLimitOp ℕ dmNonDiagonalLimit
      isPreconvergence_dmNonDiagonalLimit
    (∀ (A : Set ℕ) (ε : ℝ≥0∞) (x : ℕ),
      (⨅ (G : Filter ℕ) (_ : A ∈ G.grill), approach G x) ≤
        (⨅ (G : Filter ℕ)
          (_ : {y : ℕ | (⨅ (H : Filter ℕ) (_ : A ∈ H.grill), approach H y) ≤ ε} ∈ G.grill),
          approach G x) + ε) ∧
      ¬ PreconvergenceApproachSpace.IsApproach ℕ := by
  let _ := PreconvergenceApproachSpace.ofLimitOp ℕ dmNonDiagonalLimit
    isPreconvergence_dmNonDiagonalLimit
  refine ⟨fun A ε x ↦ ?_, fun hAp ↦ ?_⟩
  · rw [ofLimitOp_approach_iInf_grill_eq]
    by_cases heps : ε = ⊤
    · subst heps
      rw [add_top]
      exact le_top
    · have hthick :
          {y : ℕ | (⨅ (H : Filter ℕ) (_ : A ∈ H.grill), approach H y) ≤ ε} =
            FilterConvergence.adherence dmNonDiagonalLimit A := by
        ext y
        simp only [Set.mem_ofPred_eq, ofLimitOp_approach_iInf_grill_eq]
        split_ifs with hy <;> simp [hy, heps]
      rw [hthick, ofLimitOp_approach_iInf_grill_eq, dmNonDiagonalLimit_adherence_idem]
      exact le_self_add
  · classical
    let F : Filter ℕ := (oddUltrafilter : Filter ℕ)
    let G : ℕ → Filter ℕ := fun t ↦
      if h : ∃ n : ℕ, t = 2 * n + 1 then
        (seqUltrafilter (2 * Classical.choose (α := ℕ) h + 1) : Filter ℕ) ⊔
          (seqUltrafilter (2 * Classical.choose (α := ℕ) h + 2) : Filter ℕ)
      else pure t
    have hdiag := @PreconvergenceApproachSpace.IsApproach.approach_bind_le ℕ
      (PreconvergenceApproachSpace.ofLimitOp ℕ dmNonDiagonalLimit
        isPreconvergence_dmNonDiagonalLimit) hAp F G 0
    have hF0 : approach F 0 = 0 := by
      rw [PreconvergenceApproachSpace.ofLimitOp_approach]
      have hmem : (0 : ℕ) ∈ dmNonDiagonalLimit F := Or.inl ⟨rfl, Or.inr (Or.inl le_rfl)⟩
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)
    have hGt : ∀ t : ℕ, approach (G t) t = 0 := by
      intro t
      rw [PreconvergenceApproachSpace.ofLimitOp_approach]
      have hmem : t ∈ dmNonDiagonalLimit (G t) := by
        dsimp only [G]
        split_ifs with hex
        · set n := Classical.choose (α := ℕ) hex
          have htn : t = 2 * n + 1 := Classical.choose_spec hex
          exact Or.inr (Or.inl ⟨n, htn, sup_le (le_sup_right.trans le_sup_left) le_sup_right⟩)
        · obtain h0 | ⟨m, hm⟩ | ⟨m, hm⟩ :
              t = 0 ∨ (∃ m : ℕ, t = 2 * m + 1) ∨ (∃ m : ℕ, t = 2 * (m + 1)) := by
            rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
            · cases k with
              | zero => exact Or.inl (by omega)
              | succ m => exact Or.inr (Or.inr ⟨m, by omega⟩)
            · exact Or.inr (Or.inl ⟨k, hk⟩)
          · subst h0
            exact Or.inl ⟨rfl, Or.inl le_rfl⟩
          · subst hm
            exact Or.inr (Or.inl ⟨m, rfl, le_sup_left.trans le_sup_left⟩)
          · exact Or.inr (Or.inr ⟨⟨m, hm⟩, le_rfl⟩)
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)
    have hsup0 : (⨆ t : ℕ, approach (G t) t) = 0 := by
      simp [hGt]
    have hbindTop : approach (F.bind G) 0 = ⊤ := by
      rw [PreconvergenceApproachSpace.ofLimitOp_approach]
      have hnotMem : (0 : ℕ) ∉ dmNonDiagonalLimit (F.bind G) := by
        rintro (⟨_, h0 | hU | ⟨W, _, _, hFW⟩⟩ | ⟨n, h0, _⟩ | ⟨⟨m, h0⟩, _⟩)
        · have hmem0 : ({0} : Set ℕ) ∈ pure (0 : ℕ) :=
            Filter.mem_pure.mpr (Set.mem_singleton 0)
          rcases Filter.mem_bind.mp (h0 hmem0) with ⟨T, hTF, hT⟩
          obtain ⟨t, htT, htodd⟩ :=
            Filter.nonempty_of_mem (Filter.inter_mem hTF oddNaturals_mem_oddUltrafilter)
          have hex : ∃ n : ℕ, t = 2 * n + 1 := htodd
          have h0Gt : ({0} : Set ℕ) ∈ G t := hT t htT
          dsimp only [G] at h0Gt
          simp only [hex, ↓reduceDIte, Filter.mem_sup] at h0Gt
          set n := Classical.choose (α := ℕ) hex
          obtain ⟨y, hy0, hyB⟩ := Filter.nonempty_of_mem
            (Filter.inter_mem h0Gt.1 (dyadicOddBlock_mem_seqUltrafilter (2 * n + 1)))
          exact zero_notMem_dyadicOddBlock (2 * n + 1) (hy0 ▸ hyB)
        · rcases Filter.mem_bind.mp (hU oddNaturals_mem_oddUltrafilter) with ⟨T, hTF, hT⟩
          obtain ⟨t, htT, htodd⟩ :=
            Filter.nonempty_of_mem (Filter.inter_mem hTF oddNaturals_mem_oddUltrafilter)
          have hex : ∃ n : ℕ, t = 2 * n + 1 := htodd
          have hOGt : oddNaturals ∈ G t := hT t htT
          dsimp only [G] at hOGt
          simp only [hex, ↓reduceDIte, Filter.mem_sup] at hOGt
          set n := Classical.choose (α := ℕ) hex
          obtain ⟨y, hyO, hyB⟩ := Filter.nonempty_of_mem
            (Filter.inter_mem hOGt.1 (dyadicOddBlock_mem_seqUltrafilter (2 * n + 1)))
          exact Set.disjoint_left.mp (disjoint_oddNaturals_dyadicSucc (2 * n)) hyO hyB
        · rcases Ultrafilter.mem_or_compl_mem W allEvenColumn with hcol | hcolc
          · rcases Filter.mem_bind.mp (hFW hcol) with ⟨T, hTF, hT⟩
            obtain ⟨t, htT, htodd⟩ :=
              Filter.nonempty_of_mem (Filter.inter_mem hTF oddNaturals_mem_oddUltrafilter)
            have hex : ∃ n : ℕ, t = 2 * n + 1 := htodd
            have hcolGt : allEvenColumn ∈ G t := hT t htT
            dsimp only [G] at hcolGt
            simp only [hex, ↓reduceDIte, Filter.mem_sup] at hcolGt
            set n := Classical.choose (α := ℕ) hex
            obtain ⟨y, hycol, hyB⟩ := Filter.nonempty_of_mem
              (Filter.inter_mem hcolGt.2 (dyadicOddBlock_mem_seqUltrafilter (2 * n + 2)))
            rw [allEvenColumn, Set.mem_iUnion] at hycol
            rcases hycol with ⟨k, hyk⟩
            exact Set.disjoint_left.mp
              (disjoint_dyadicOddBlock (by omega : 2 * k + 1 ≠ 2 * n + 2)) hyk hyB
          · rcases Filter.mem_bind.mp (hFW hcolc) with ⟨T, hTF, hT⟩
            obtain ⟨t, htT, htodd⟩ :=
              Filter.nonempty_of_mem (Filter.inter_mem hTF oddNaturals_mem_oddUltrafilter)
            have hex : ∃ n : ℕ, t = 2 * n + 1 := htodd
            have hcolcGt : allEvenColumnᶜ ∈ G t := hT t htT
            dsimp only [G] at hcolcGt
            simp only [hex, ↓reduceDIte, Filter.mem_sup] at hcolcGt
            set n := Classical.choose (α := ℕ) hex
            obtain ⟨y, hycolc, hyB⟩ := Filter.nonempty_of_mem
              (Filter.inter_mem hcolcGt.1 (dyadicOddBlock_mem_seqUltrafilter (2 * n + 1)))
            apply hycolc
            rw [allEvenColumn, Set.mem_iUnion]
            exact ⟨n, hyB⟩
        · omega
        · omega
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnotMem h)
    rw [hbindTop, hF0, hsup0, add_zero] at hdiag
    exact ENNReal.top_ne_zero (le_antisymm hdiag zero_le)

end AdherenceDiagonalExample

end Papers.arxiv_2602_12149

end
