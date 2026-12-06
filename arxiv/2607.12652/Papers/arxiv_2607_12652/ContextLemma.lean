module

/- Source paper attribution (adapted work):
   Adapted from: Lea Trogni, Gabriele Cecilia, and Alberto Momigliano,
   "Barbed Similarity for the pi-Calculus in Beluga: A Case Study in Coinductive Reasoning",
   arXiv:2607.12652 (v1), https://arxiv.org/abs/2607.12652v1, EPTCS 448, 2026, pp. 1-17,
   DOI: 10.4204/EPTCS.448.1.
   Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2607_12652.BarbedSim

/-!
# Context Lemma for Strong Barbed Similarity (`arXiv:2607.12652v1`)

This module formalizes Section 4 of Trogni, Cecilia, and Momigliano (*Barbed Similarity for the
$\pi$-Calculus in Beluga: A Case Study in Coinductive Reasoning*, `arXiv:2607.12652v1`,
`sections/context_lemma.tex`), culminating in Theorem 4.1 (the Context Lemma): closing strong
barbed similarity under simultaneous substitutions and parallel composition (`BarbPre'`) yields a
precongruence included in strong barbed precongruence (`BarbPrecong`).

## Main declarations

- `PiCalculus.BarbPre'`: substitution-and-parallel closure of strong barbed similarity
  ($\lesssim' = \{(P, Q) \mid \forall R, \sigma,\; P\sigma \mid R \dot{\lesssim} Q\sigma \mid R\}$).
- `PiCalculus.step_subst_inv_out`, `PiCalculus.step_subst_inv_inp`,
  `PiCalculus.step_subst_inv_bout`, `PiCalculus.step_subst_inv`,
  `PiCalculus.step_subst_inv_counterexample`: Lemma 4.1 (`le:auxsubst`), decomposing non-$\tau$
  transitions of $P\sigma$ into transitions of $P$ (unconditionally by action shape, and with
  exact action equality $\alpha = \beta\sigma$ when $\mathrm{bn}(\alpha) \cap \mathrm{fn}(P) =
  \emptyset$, plus a counterexample when $\mathrm{bn}(\alpha)$ intersects $\mathrm{fn}(P)$).
- `PiCalculus.BarbPre'.to_barbSim`: Lemma 4.2 (`le:inclbarbsim`),
  $\lesssim' \subseteq \dot{\lesssim}$.
- `PiCalculus.barbSim_inp_subst_par`, `PiCalculus.barbSim_out_subst_par`,
  `PiCalculus.barbSim_rep_subst_par`: Lemma 4.3 (`le:auxbarbsim`), showing $\mathcal{R}_1,
  \mathcal{R}_2, \mathcal{R}_3 \subseteq \dot{\lesssim}$ (using the up-to-$\dot{\lesssim}$
  technique and Lemma 2.1.2 for $\mathcal{R}_3$).
- `PiCalculus.BarbPre'.isPrecongruence`: Lemma 4.4 (`le:isprecong`), $\lesssim'$ is a
  precongruence.
- `PiCalculus.BarbPre'.to_largestPrecong`: Lemma 4.5, $\lesssim'$ is included in the largest
  precongruence included in $\dot{\lesssim}$.
- `PiCalculus.context_lemma`: Theorem 4.1 (Context Lemma), $\lesssim' \subseteq \lesssim$.
- `PiCalculus.context_lemma_rep_witness`: intended-domain non-vacuity witness applying
  `context_lemma` to distinct replicated processes.

## Source correspondence

Corresponds to `sections/context_lemma.tex` (Section 4):
- Relation $\lesssim'$ (`BarbPre'`): `PiCalculus.BarbPre'`.
- Lemma 4.1 (`le:auxsubst`): `PiCalculus.step_subst_inv_out`, `PiCalculus.step_subst_inv_inp`,
  `PiCalculus.step_subst_inv_bout`, `PiCalculus.step_subst_inv`,
  `PiCalculus.step_subst_inv_counterexample`.
- Lemma 4.2 (`le:inclbarbsim`): `PiCalculus.BarbPre'.to_barbSim`.
- Lemma 4.3 (`le:auxbarbsim`, items 1–3): `PiCalculus.barbSim_inp_subst_par`,
  `PiCalculus.barbSim_out_subst_par`, `PiCalculus.barbSim_rep_subst_par`.
- Lemma 4.4 (`le:isprecong`): `PiCalculus.BarbPre'.isPrecongruence`.
- Lemma 4.5 (unnumbered, `context_lemma.tex` line 96): `PiCalculus.BarbPre'.to_largestPrecong`.
- Theorem 4.1 (Context Lemma, `context_lemma.tex` line 103): `PiCalculus.context_lemma`.
-/

public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-! ### Substitution-and-Parallel Closure (`BarbPre'`) -/

/-- Substitution-and-parallel closure `\lesssim'` of strong barbed similarity:
`P \lesssim' Q` iff for all processes `R` and finite-support substitutions `σ`,
`Pσ | R \dot{\lesssim} Qσ | R`. -/
@[expose] def BarbPre' (P Q : Proc) : Prop :=
  ∀ (R : Proc) (σ : Subst), BarbSim (.par (P.subst σ) R) (.par (Q.subst σ) R)

lemma barbPre'_def (P Q : Proc) :
    BarbPre' P Q = ∀ (R : Proc) (σ : Subst), BarbSim (.par (P.subst σ) R) (.par (Q.subst σ) R) :=
  rfl

/-! ### Lemma 4.1 (`le:auxsubst`): Transitions of Substituted Processes -/

private lemma step_subst_zero_inv {σ : Subst} {α : Action} {P' : Proc}
    (h : Step (Proc.zero.subst σ) α P') : False := by
  rw [Proc.subst_zero] at h
  exact h.inv_zero

private lemma step_subst_inp_inv {a b : Name} {P P' : Proc} {σ : Subst} {α : Action}
    (h : Step ((Proc.inp a b P).subst σ) α P') : ∃ z, α = .inp (σ a) z := by
  obtain ⟨w, hw⟩ := exists_freshName ((P.freeNames.erase b).image σ)
  rw [Proc.subst_inp_fresh hw] at h
  rcases h.inv_inp with ⟨z, hEq, _, _, _⟩
  exact ⟨z, hEq⟩

private lemma step_subst_par_inv {P Q R : Proc} {σ : Subst} {α : Action}
    (h : Step ((Proc.par P Q).subst σ) α R) (hne : α ≠ .tau) :
    (∃ P₁, Step (P.subst σ) α P₁) ∨ (∃ Q₁, Step (Q.subst σ) α Q₁) := by
  rw [Proc.subst_par] at h
  rcases h.inv_par with
    ⟨P₁, hP, _, _⟩ | ⟨Q₁, hQ, _, _⟩ |
    ⟨_, _, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, _, hEq, _, _, _⟩ |
    ⟨_, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, hEq, _, _, _⟩
  · exact Or.inl ⟨P₁, hP⟩
  · exact Or.inr ⟨Q₁, hQ⟩
  · exact False.elim (hne hEq)
  · exact False.elim (hne hEq)
  · exact False.elim (hne hEq)
  · exact False.elim (hne hEq)

/-- Free-output inversion for substituted processes: if `Pσ --[\bar{x}y]--> P'`, then there exist
`x₀, y₀, P''` such that `P --[\bar{x₀}y₀]--> P''` with `σ x₀ = x` and `σ y₀ = y`. -/
theorem step_subst_inv_out {P P' : Proc} {σ : Subst} {x y : Name}
    (h : Step (P.subst σ) (.out x y) P') :
    ∃ x₀ y₀ P'', Step P (.out x₀ y₀) P'' ∧ σ x₀ = x ∧ σ y₀ = y := by
  induction P using Proc.recOn_proc generalizing σ x y P' with
  | hzero => exact False.elim (step_subst_zero_inv h)
  | hinp a b P _ => rcases step_subst_inp_inv h with ⟨_, hEq⟩; cases hEq
  | hout a b P _ =>
      rw [Proc.subst_out] at h
      rcases h.inv_out with ⟨hEq, _⟩
      cases hEq
      exact ⟨a, b, P, Step.out a b P, rfl, rfl⟩
  | hpar P Q ihP ihQ =>
      rcases step_subst_par_inv h (fun heq ↦ by cases heq) with ⟨P₁, hP⟩ | ⟨Q₁, hQ⟩
      · obtain ⟨x₀, y₀, P'', hstep, hx, hy⟩ := ihP hP
        exact ⟨x₀, y₀, .par P'' Q, Step.parL Q hstep (by simp), hx, hy⟩
      · obtain ⟨x₀, y₀, Q'', hstep, hx, hy⟩ := ihQ hQ
        exact ⟨x₀, y₀, .par P Q'', Step.parR P hstep (by simp), hx, hy⟩
  | hres b P ih =>
      obtain ⟨w, hw⟩ := exists_freshName ((P.freeNames.erase b).image σ ∪ P.freeNames ∪ {b})
      have hwimg : w ∉ (P.freeNames.erase b).image σ := fun hm ↦ hw (by simp [hm])
      rw [Proc.subst_res_fresh hwimg] at h
      rcases h.inv_res_out with ⟨hwx, hwy, P₁, hP₁, _⟩
      obtain ⟨x₀, y₀, P'', hstep, hx, hy⟩ := ih hP₁
      have hx₀b : x₀ ≠ b := by
        rintro rfl
        rw [Subst.update_self] at hx
        exact hwx hx
      have hy₀b : y₀ ≠ b := by
        rintro rfl
        rw [Subst.update_self] at hy
        exact hwy hy
      rw [Subst.update_of_ne _ hx₀b] at hx
      rw [Subst.update_of_ne _ hy₀b] at hy
      exact ⟨x₀, y₀, .res b P'', Step.res b hstep (by simp [Ne.symm hx₀b, Ne.symm hy₀b]), hx, hy⟩
  | hrep P ih =>
      rw [Proc.subst_rep] at h
      rcases h.inv_rep_of_ne_tau (fun heq ↦ by cases heq) with ⟨P₁, hP₁, _⟩
      obtain ⟨x₀, y₀, P'', hstep, hx, hy⟩ := ih hP₁
      exact ⟨x₀, y₀, .par P'' (.rep P), Step.rep hstep, hx, hy⟩

/-- Input inversion for substituted processes: if `Pσ --[x(z)]--> P'`, then there exist
`x₀, z₀, P''` such that `P --[x₀(z₀)]--> P''` with `σ x₀ = x`. -/
theorem step_subst_inv_inp {P P' : Proc} {σ : Subst} {x z : Name}
    (h : Step (P.subst σ) (.inp x z) P') :
    ∃ x₀ z₀ P'', Step P (.inp x₀ z₀) P'' ∧ σ x₀ = x := by
  induction P using Proc.recOn_proc generalizing σ x z P' with
  | hzero => exact False.elim (step_subst_zero_inv h)
  | hinp a b P _ =>
      rcases step_subst_inp_inv h with ⟨_, hEq⟩
      cases hEq
      obtain ⟨z₀, P'', hstep⟩ := Step.exists_inp a b P
      exact ⟨a, z₀, P'', hstep, rfl⟩
  | hout a b P _ =>
      rw [Proc.subst_out] at h
      cases h.inv_out.1
  | hpar P Q ihP ihQ =>
      rcases step_subst_par_inv h (fun heq ↦ by cases heq) with ⟨P₁, hP⟩ | ⟨Q₁, hQ⟩
      · obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ihP hP
        obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
        have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
        have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
        exact ⟨x₀, u, .par (P''.swap z₀ u) Q,
          Step.parL Q (hstep.rename_inp huP) (by simp [huQ]), hx⟩
      · obtain ⟨x₀, z₀, Q'', hstep, hx⟩ := ihQ hQ
        obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
        have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
        have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
        exact ⟨x₀, u, .par P (Q''.swap z₀ u),
          Step.parR P (hstep.rename_inp huQ) (by simp [huP]), hx⟩
  | hres b P ih =>
      obtain ⟨w, hw⟩ := exists_freshName ((P.freeNames.erase b).image σ ∪ P.freeNames ∪ {b})
      have hwimg : w ∉ (P.freeNames.erase b).image σ := fun hm ↦ hw (by simp [hm])
      rw [Proc.subst_res_fresh hwimg] at h
      have hbarb : BarbIn (.res w (P.subst (σ.update b w))) x := ⟨z, P', h⟩
      rcases (barbIn_res_iff w x _).mp hbarb with ⟨hwx, z', P₁, hP₁⟩
      obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ih hP₁
      have hx₀b : x₀ ≠ b := by
        rintro rfl
        rw [Subst.update_self] at hx
        exact hwx hx
      rw [Subst.update_of_ne _ hx₀b] at hx
      obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ {b})
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have hub : u ≠ b := fun hm ↦ hu (by simp [hm])
      exact ⟨x₀, u, .res b (P''.swap z₀ u),
        Step.res b (hstep.rename_inp huP) (by simp [Ne.symm hx₀b, Ne.symm hub]), hx⟩
  | hrep P ih =>
      rw [Proc.subst_rep] at h
      rcases h.inv_rep_of_ne_tau (fun heq ↦ by cases heq) with ⟨P₁, hP₁, _⟩
      obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ih hP₁
      exact ⟨x₀, z₀, .par P'' (.rep P), Step.rep hstep, hx⟩

/-- Bound-output inversion for substituted processes: if `Pσ --[\bar{x}(z)]--> P'`, then there
exist `x₀, z₀, P''` such that `P --[\bar{x₀}(z₀)]--> P''` with `σ x₀ = x`. -/
theorem step_subst_inv_bout {P P' : Proc} {σ : Subst} {x z : Name}
    (h : Step (P.subst σ) (.bout x z) P') :
    ∃ x₀ z₀ P'', Step P (.bout x₀ z₀) P'' ∧ σ x₀ = x := by
  induction P using Proc.recOn_proc generalizing σ x z P' with
  | hzero => exact False.elim (step_subst_zero_inv h)
  | hinp a b P _ => rcases step_subst_inp_inv h with ⟨_, hEq⟩; cases hEq
  | hout a b P _ =>
      rw [Proc.subst_out] at h
      cases h.inv_out.1
  | hpar P Q ihP ihQ =>
      rcases step_subst_par_inv h (fun heq ↦ by cases heq) with ⟨P₁, hP⟩ | ⟨Q₁, hQ⟩
      · obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ihP hP
        obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
        have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
        have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
        exact ⟨x₀, u, .par (P''.swap z₀ u) Q,
          Step.parL Q (hstep.rename_bout huP) (by simp [huQ]), hx⟩
      · obtain ⟨x₀, z₀, Q'', hstep, hx⟩ := ihQ hQ
        obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
        have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
        have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
        exact ⟨x₀, u, .par P (Q''.swap z₀ u),
          Step.parR P (hstep.rename_bout huQ) (by simp [huP]), hx⟩
  | hres b P ih =>
      obtain ⟨w, hw⟩ := exists_freshName ((P.freeNames.erase b).image σ ∪ P.freeNames ∪ {b})
      have hwimg : w ∉ (P.freeNames.erase b).image σ := fun hm ↦ hw (by simp [hm])
      rw [Proc.subst_res_fresh hwimg] at h
      have hwx : w ≠ x := by
        rintro rfl
        have hm := h.freeNames_action_subset (by simp : w ∈ (Action.bout w z).freeNames)
        simp at hm
      rcases h.inv_res with ⟨v, P₁, hv, _, hstep1, _⟩ | ⟨a, z', hEq, hza, _, hstep1⟩
      · have hvx : v ≠ x := fun heq ↦ hv (heq ▸ by simp)
        have hsw := hstep1.swap w v
        rw [Proc.swap_swap, Action.swap_bout,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hvx)] at hsw
        obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ih hsw
        have hx₀b : x₀ ≠ b := by
          rintro rfl
          rw [Subst.update_self] at hx
          exact hwx hx
        rw [Subst.update_of_ne _ hx₀b] at hx
        obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ {b})
        have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
        have hub : u ≠ b := fun hm ↦ hu (by simp [hm])
        exact ⟨x₀, u, .res b (P''.swap z₀ u),
          Step.res b (hstep.rename_bout huP) (by simp [Ne.symm hx₀b, Ne.symm hub]), hx⟩
      · cases hEq
        have hsw := hstep1.swap w z
        rw [Proc.swap_swap, Action.swap_out,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hza),
          Equiv.swap_apply_right] at hsw
        obtain ⟨x₀, y₀, P'', hstep, hx, hy⟩ := step_subst_inv_out hsw
        have hx₀b : x₀ ≠ b := by
          rintro rfl
          rw [Subst.update_self] at hx
          exact hwx hx
        rw [Subst.update_of_ne _ hx₀b] at hx
        have hy₀b : y₀ = b := by
          by_contra hne
          rw [Subst.update_of_ne _ hne] at hy
          have hy₀P : y₀ ∈ P.freeNames := hstep.freeNames_action_subset (by simp)
          exact hwimg (Finset.mem_image.mpr ⟨y₀, Finset.mem_erase.mpr ⟨hne, hy₀P⟩, hy⟩)
        subst hy₀b
        exact ⟨x₀, y₀, P'', Step.openOut hstep (Ne.symm hx₀b), hx⟩
  | hrep P ih =>
      rw [Proc.subst_rep] at h
      rcases h.inv_rep_of_ne_tau (fun heq ↦ by cases heq) with ⟨P₁, hP₁, _⟩
      obtain ⟨x₀, z₀, P'', hstep, hx⟩ := ih hP₁
      exact ⟨x₀, z₀, .par P'' (.rep P), Step.rep hstep, hx⟩

/-- Non-internal transition inversion under simultaneous substitution: if `Pσ --[α]--> P'`,
`α ≠ τ`, and `bn(α) ∩ fn(P) = ∅`, then there exist `β, P''` such that `P --[β]--> P''` and
`α = βσ`. -/
theorem step_subst_inv {P P' : Proc} {σ : Subst} {α : Action}
    (h : Step (P.subst σ) α P') (hne : α ≠ .tau)
    (hdisj : Disjoint α.boundNames P.freeNames) :
    ∃ β P'', Step P β P'' ∧ α = β.subst σ := by
  cases α with
  | tau => exact False.elim (hne rfl)
  | out x y =>
      obtain ⟨x₀, y₀, P'', hstep, hx, hy⟩ := step_subst_inv_out h
      exact ⟨.out x₀ y₀, P'', hstep, by simp [hx, hy]⟩
  | inp x z =>
      obtain ⟨x₀, z₀, P'', hstep, hx⟩ := step_subst_inv_inp h
      have hzP : z ∉ P.freeNames := Finset.disjoint_left.mp hdisj (by simp)
      exact ⟨.inp x₀ z, P''.swap z₀ z, hstep.rename_inp hzP, by simp [hx]⟩
  | bout x z =>
      obtain ⟨x₀, z₀, P'', hstep, hx⟩ := step_subst_inv_bout h
      have hzP : z ∉ P.freeNames := Finset.disjoint_left.mp hdisj (by simp)
      exact ⟨.bout x₀ z, P''.swap z₀ z, hstep.rename_bout hzP, by simp [hx]⟩

/-- Sharpness counterexample for `step_subst_inv`: without `Disjoint α.boundNames P.freeNames`,
`P = 0(2).\bar{3}3.\mathbf{0}` and `σ = {4/3}` satisfy `Pσ --[0(3)]--> \bar{4}4.\mathbf{0}`,
yet `P` cannot perform any `a(3)` because `3 ∈ fn(P)`. -/
theorem step_subst_inv_counterexample :
    ∃ (P P' : Proc) (σ : Subst) (α : Action),
      Step (P.subst σ) α P' ∧ α ≠ .tau ∧ ¬ ∃ β P'', Step P β P'' ∧ α = β.subst σ := by
  let P : Proc := .inp 0 2 (.out 3 3 .zero)
  let σ : Subst := Subst.single 3 4
  have hPσ : P.subst σ = .inp 0 3 (.out 4 4 .zero) := by
    have hfresh : (2 : Name) ∉ ((Proc.out 3 3 .zero).freeNames.erase 2).image σ := by
      simp [σ]
    rw [Proc.subst_inp_fresh hfresh]
    have hbody : (Proc.out 3 3 .zero).subst (σ.update 2 2) = .out 4 4 .zero := by
      simp [σ]
    rw [hbody]
    have h3 : (3 : Name) ∉ (Proc.out 4 4 .zero).freeNames := by simp
    have hα := (Proc.inp_eq_inp_iff (x₁ := 0) (y₁ := 2) (x₂ := 0) (y₂ := 3)
      (P₁ := .out 4 4 .zero) (P₂ := (Proc.out 4 4 .zero).swap 2 3)).mpr ⟨rfl, Or.inr h3, rfl⟩
    simpa [σ, Proc.swap_out, Equiv.swap_apply_of_ne_of_ne] using hα
  refine ⟨P, .out 4 4 .zero, σ, .inp 0 3, ?_, (fun h ↦ by cases h), ?_⟩
  · rw [hPσ]
    exact Step.inp 0 3 (.out 4 4 .zero) (by decide)
  · rintro ⟨β, P'', hstep, hEq⟩
    cases β with
    | inp a b =>
        simp only [Action.subst_inp, Action.inp.injEq] at hEq
        rcases hEq with ⟨_, rfl⟩
        have hnot := hstep.notMem_freeNames_of_inp
        simp [P] at hnot
    | out _ _ => simp at hEq
    | bout _ _ => simp at hEq
    | tau => simp at hEq

/-! ### Lemma 4.2 (`le:inclbarbsim`): Inclusion in Strong Barbed Similarity -/

/-- Inclusion of `BarbPre'` in strong barbed similarity. -/
theorem BarbPre'.to_barbSim {P Q : Proc} (h : BarbPre' P Q) : BarbSim P Q := by
  have h1 : BarbSim P (.par (P.subst Subst.id) .zero) := by
    rw [Proc.subst_id]
    exact BarbSim.of_structCong (StructCong.symm (StructCong.par_unit P))
  have h2 : BarbSim (.par (P.subst Subst.id) .zero) (.par (Q.subst Subst.id) .zero) :=
    h .zero Subst.id
  have h3 : BarbSim (.par (Q.subst Subst.id) .zero) Q := by
    rw [Proc.subst_id]
    exact BarbSim.of_structCong (StructCong.par_unit Q)
  exact (h1.trans h2).trans h3

/-! ### Lemma 4.3 (`le:auxbarbsim`): Auxiliary Relations in Strong Barbed Similarity -/

private lemma subst_single_swap_or_eq {P : Proc} {y z b : Name} (hz : z = y ∨ z ∉ P.freeNames) :
    (P.swap y z).subst (Subst.single z b) = P.subst (Subst.single y b) := by
  rcases hz with rfl | hz
  · simp
  · rw [Proc.subst_swap]
    refine Proc.subst_congr ?_
    intro u hu
    have huz : u ≠ z := fun h ↦ hz (h ▸ hu)
    simp only [Subst.comp_apply, Subst.ofSwap_apply, Subst.single_apply]
    by_cases huy : u = y
    · subst huy; simp
    · rw [Equiv.swap_apply_of_ne_of_ne huy huz]
      simp [huy, huz]

private lemma swap_swap_of_notMem {P : Proc} {y z w : Name}
    (hz : z = y ∨ z ∉ P.freeNames) (hw : w ∉ P.freeNames) :
    (P.swap y z).swap z w = P.swap y w := by
  have h1 : Proc.res z (P.swap y z) = Proc.res y P :=
    (Proc.res_eq_res_iff.mpr ⟨hz, rfl⟩).symm
  have h2 : Proc.res y P = Proc.res w (P.swap y w) :=
    Proc.res_eq_res_iff.mpr ⟨Or.inr hw, rfl⟩
  exact (Proc.res_eq_res_iff.mp (h1.trans h2)).2.symm

/-- Input-prefixed substitution-parallel closure of `BarbPre'` is included in `BarbSim`. -/
theorem barbSim_inp_subst_par {P Q R : Proc} {x y : Name} {σ : Subst} (h : BarbPre' P Q) :
    BarbSim (.par (.inp x y (P.subst σ)) R) (.par (.inp x y (Q.subst σ)) R) := by
  let S : Proc → Proc → Prop := fun A B ↦
    (∃ x y P Q σ R, BarbPre' P Q ∧
      A = .par (.inp x y (P.subst σ)) R ∧ B = .par (.inp x y (Q.subst σ)) R) ∨
    BarbSim A B
  refine BarbSim.coind (R := S) ?_ (Or.inl ⟨x, y, P, Q, σ, R, h, rfl, rfl⟩)
  rintro A B (⟨x, y, P, Q, σ, R, hPQ, rfl, rfl⟩ | hsim)
  · refine ⟨?_, ?_, ?_⟩
    · intro u hb
      simp only [barbIn_par_iff, barbIn_inp_iff] at hb ⊢
      exact hb
    · intro u hb
      simp only [barbOut_par_iff] at hb ⊢
      rcases hb with h1 | h2
      · exact False.elim (barbOut_inp_iff x y u _ h1)
      · exact Or.inr h2
    · intro T hstep
      rcases hstep.inv_par with
        ⟨_, h1, _, _⟩ |
        ⟨R', hR', _, rfl⟩ |
        ⟨_, _, _, _, _, _, h1, _, _⟩ |
        ⟨a, b, z, P₁, R', _, h1, hR', rfl⟩ |
        ⟨_, _, _, _, _, h1, _, _⟩ |
        ⟨a, z, P₁, R', _, h1, hR', rfl⟩
      · rcases h1.inv_inp with ⟨_, hEq, _, _, _⟩; cases hEq
      · exact ⟨.par (.inp x y (Q.subst σ)) R', Step.parR _ hR' (by simp),
          Or.inl ⟨x, y, P, Q, σ, R', hPQ, rfl, rfl⟩⟩
      · rcases h1.inv_inp with ⟨_, hEq, _, _, _⟩; cases hEq
      · rcases h1.inv_inp with ⟨z', hEq, _, hz, rfl⟩
        cases hEq
        obtain ⟨w, hw⟩ := exists_freshName ((Q.subst σ).freeNames ∪ {x})
        have hwQ : w ∉ (Q.subst σ).freeNames := fun hm ↦ hw (Finset.mem_union_left _ hm)
        have hwx : w ≠ x := fun hm ↦ hw (Finset.mem_union_right _ (by simp [hm]))
        have hQstep : Step (.inp x y (Q.subst σ)) (.inp x w) ((Q.subst σ).swap y w) :=
          Step.inp_alpha_step hwx (Or.inr hwQ)
        refine ⟨.par (((Q.subst σ).swap y w).subst (Subst.single w b)) R',
          Step.comR hQstep hR', Or.inr ?_⟩
        rw [subst_single_swap_or_eq hz, subst_single_swap_or_eq (Or.inr hwQ),
          Proc.subst_subst, Proc.subst_subst]
        exact hPQ R' ((Subst.single y b).comp σ)
      · rcases h1.inv_inp with ⟨_, hEq, _, _, _⟩; cases hEq
      · rcases h1.inv_inp with ⟨z', hEq, _, hz, rfl⟩
        cases hEq
        obtain ⟨w, hw⟩ := exists_freshName
          ((P.subst σ).freeNames ∪ (Q.subst σ).freeNames ∪ R.freeNames ∪ R'.freeNames ∪ {x, y, z})
        have hwP : w ∉ (P.subst σ).freeNames := fun hm ↦
          hw (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hm))))
        have hwQ : w ∉ (Q.subst σ).freeNames := fun hm ↦
          hw (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hm))))
        have hwR : w ∉ R.freeNames := fun hm ↦
          hw (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
        have hwR' : w ∉ R'.freeNames := fun hm ↦
          hw (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        have hwx : w ≠ x := fun hm ↦ hw (Finset.mem_union_right _ (by simp [hm]))
        have hwy : w ≠ y := fun hm ↦ hw (Finset.mem_union_right _ (by simp [hm]))
        have hwz : w ≠ z := fun hm ↦ hw (Finset.mem_union_right _ (by simp [hm]))
        have hQstep : Step (.inp x y (Q.subst σ)) (.inp x w) ((Q.subst σ).swap y w) :=
          Step.inp_alpha_step hwx (Or.inr hwQ)
        have hRw : Step R (.bout x w) (R'.swap z w) := hR'.rename_bout hwR
        refine ⟨.res w (.par ((Q.subst σ).swap y w) (R'.swap z w)),
          Step.closeR hQstep hRw, Or.inr ?_⟩
        have hwPsw : w ∉ ((P.subst σ).swap y z).freeNames := by
          rw [Proc.swap_def, Proc.mem_freeNames_perm, Equiv.swap_inv,
            Equiv.swap_apply_of_ne_of_ne hwy hwz]
          exact hwP
        have hresL : Proc.res z (.par ((P.subst σ).swap y z) R') =
            .res w (.par ((P.subst σ).swap y w) (R'.swap z w)) := by
          have hwpar : w ∉ (Proc.par ((P.subst σ).swap y z) R').freeNames := by
            simp [hwPsw, hwR']
          have h1 := (Proc.res_eq_res_iff (y₁ := z)).mpr ⟨Or.inr hwpar, rfl⟩
          simpa [Proc.swap_par, swap_swap_of_notMem hz hwP] using h1
        rw [hresL, ← Proc.subst_single_eq_swap hwP, ← Proc.subst_single_eq_swap hwQ,
          Proc.subst_subst, Proc.subst_subst]
        exact BarbSim.res w (hPQ (R'.swap z w) ((Subst.single y w).comp σ))
  · refine ⟨fun u hb ↦ hsim.barbIn hb, fun u hb ↦ hsim.barbOut hb, fun A' hA' ↦ ?_⟩
    obtain ⟨B', hB', hsim'⟩ := hsim.tau hA'
    exact ⟨B', hB', Or.inr hsim'⟩

/-- Output-prefixed substitution-parallel closure of `BarbPre'` is included in `BarbSim`. -/
theorem barbSim_out_subst_par {P Q R : Proc} {x y : Name} {σ : Subst} (h : BarbPre' P Q) :
    BarbSim (.par (.out x y (P.subst σ)) R) (.par (.out x y (Q.subst σ)) R) := by
  let S : Proc → Proc → Prop := fun A B ↦
    (∃ x y P Q σ R, BarbPre' P Q ∧
      A = .par (.out x y (P.subst σ)) R ∧ B = .par (.out x y (Q.subst σ)) R) ∨
    BarbSim A B
  refine BarbSim.coind (R := S) ?_ (Or.inl ⟨x, y, P, Q, σ, R, h, rfl, rfl⟩)
  rintro A B (⟨x, y, P, Q, σ, R, hPQ, rfl, rfl⟩ | hsim)
  · refine ⟨?_, ?_, ?_⟩
    · intro u hb
      simp only [barbIn_par_iff] at hb ⊢
      rcases hb with h1 | h2
      · exact False.elim (barbIn_out_iff x y u _ h1)
      · exact Or.inr h2
    · intro u hb
      simp only [barbOut_par_iff, barbOut_out_iff] at hb ⊢
      exact hb
    · intro T hstep
      rcases hstep.inv_par with
        ⟨_, h1, _, _⟩ |
        ⟨R', hR', _, rfl⟩ |
        ⟨a, b, z, P₁, R', _, h1, hR', rfl⟩ |
        ⟨_, _, _, _, _, _, h1, _, _⟩ |
        ⟨_, _, _, _, _, h1, _, _⟩ |
        ⟨_, _, _, _, _, h1, _, _⟩
      · cases h1.inv_out.1
      · exact ⟨.par (.out x y (Q.subst σ)) R', Step.parR _ hR' (by simp),
          Or.inl ⟨x, y, P, Q, σ, R', hPQ, rfl, rfl⟩⟩
      · rcases h1.inv_out with ⟨hEq, rfl⟩
        cases hEq
        exact ⟨.par (Q.subst σ) (R'.subst (Subst.single z y)),
          Step.comL (Step.out x y (Q.subst σ)) hR',
          Or.inr (hPQ (R'.subst (Subst.single z y)) σ)⟩
      · cases h1.inv_out.1
      · cases h1.inv_out.1
      · cases h1.inv_out.1
  · refine ⟨fun u hb ↦ hsim.barbIn hb, fun u hb ↦ hsim.barbOut hb, fun A' hA' ↦ ?_⟩
    obtain ⟨B', hB', hsim'⟩ := hsim.tau hA'
    exact ⟨B', hB', Or.inr hsim'⟩

private lemma barbSim_subst_of_barbPre' {P Q : Proc} (h : BarbPre' P Q) (σ : Subst) :
    BarbSim (P.subst σ) (Q.subst σ) :=
  ((BarbSim.of_structCong (StructCong.symm (StructCong.par_unit _))).trans (h .zero σ)).trans
    (BarbSim.of_structCong (StructCong.par_unit _))

private lemma barbSim_rep_chain {P Q R : Proc} {σ : Subst} (h : BarbPre' P Q) :
    BarbSim (.par (.rep (Q.subst σ)) (.par R (.par (P.subst σ) (P.subst σ))))
      (.par (.rep (Q.subst σ)) R) := by
  let Pσ := P.subst σ
  let Qσ := Q.subst σ
  have c1 : StructCong (.par (.rep Qσ) (.par R (.par Pσ Pσ)))
      (.par Pσ (.par Pσ (.par (.rep Qσ) R))) :=
    (StructCong.par_assoc (.rep Qσ) R (.par Pσ Pσ)).trans <|
      (StructCong.par_comm (.par (.rep Qσ) R) (.par Pσ Pσ)).trans
        (StructCong.symm (StructCong.par_assoc Pσ Pσ (.par (.rep Qσ) R)))
  have s1 : BarbSim (.par Pσ (.par Pσ (.par (.rep Qσ) R)))
      (.par Qσ (.par Pσ (.par (.rep Qσ) R))) := h (.par Pσ (.par (.rep Qσ) R)) σ
  have c2 : StructCong (.par Qσ (.par Pσ (.par (.rep Qσ) R)))
      (.par Pσ (.par (.rep Qσ) R)) :=
    (StructCong.par_assoc Qσ Pσ (.par (.rep Qσ) R)).trans <|
      (StructCong.par_left (.par (.rep Qσ) R) (StructCong.par_comm Qσ Pσ)).trans <|
      (StructCong.symm (StructCong.par_assoc Pσ Qσ (.par (.rep Qσ) R))).trans <|
      StructCong.par_right Pσ <|
        (StructCong.par_assoc Qσ (.rep Qσ) R).trans
          (StructCong.par_left R (StructCong.symm (StructCong.rep_unfold Qσ)))
  have s2 : BarbSim (.par Pσ (.par (.rep Qσ) R)) (.par Qσ (.par (.rep Qσ) R)) :=
    h (.par (.rep Qσ) R) σ
  have c3 : StructCong (.par Qσ (.par (.rep Qσ) R)) (.par (.rep Qσ) R) :=
    (StructCong.par_assoc Qσ (.rep Qσ) R).trans
      (StructCong.par_left R (StructCong.symm (StructCong.rep_unfold Qσ)))
  exact (((BarbSim.of_structCong c1).trans s1).trans
    ((BarbSim.of_structCong c2).trans s2)).trans (BarbSim.of_structCong c3)

/-- Replicated substitution-parallel closure of `BarbPre'` is a strong barbed simulation up to
`BarbSim`, and therefore included in `BarbSim`. -/
theorem barbSim_rep_subst_par {P Q R : Proc} {σ : Subst} (h : BarbPre' P Q) :
    BarbSim (.par (.rep (P.subst σ)) R) (.par (.rep (Q.subst σ)) R) := by
  let R₃ : Proc → Proc → Prop := fun A B ↦
    ∃ P Q σ R, BarbPre' P Q ∧ A = .par (.rep (P.subst σ)) R ∧ B = .par (.rep (Q.subst σ)) R
  refine BarbSim.of_upTo (R := R₃) ?_ ⟨P, Q, σ, R, h, rfl, rfl⟩
  rintro _ _ ⟨P, Q, σ, R, hPQ, rfl, rfl⟩
  have hsimσ : BarbSim (P.subst σ) (Q.subst σ) := barbSim_subst_of_barbPre' hPQ σ
  refine ⟨?_, ?_, ?_⟩
  · intro u hb
    simp only [barbIn_par_iff, barbIn_rep_iff] at hb ⊢
    rcases hb with hP | hR
    · exact Or.inl (hsimσ.barbIn hP)
    · exact Or.inr hR
  · intro u hb
    simp only [barbOut_par_iff, barbOut_rep_iff] at hb ⊢
    rcases hb with hP | hR
    · exact Or.inl (hsimσ.barbOut hP)
    · exact Or.inr hR
  · intro T hstep
    obtain ⟨T₁, hstep1, hcong1⟩ :=
      structCong_step_left (StructCong.par_comm (.rep (P.subst σ)) R) hstep
    obtain ⟨Q₁, hstep2, hcong2⟩ := step_par_rep_tau hstep1
    have hstep3 : Step (.par (.rep (Q.subst σ)) (.par R (.par (P.subst σ) (P.subst σ)))) .tau
        (.par (.rep (Q.subst σ)) Q₁) :=
      Step.parR (.rep (Q.subst σ)) hstep2 (by simp)
    obtain ⟨Q', hQ', hsimQ'⟩ := (barbSim_rep_chain hPQ).tau hstep3
    refine ⟨Q', .par (.rep (P.subst σ)) Q₁, .par (.rep (Q.subst σ)) Q₁, hQ', ?_,
      ⟨P, Q, σ, Q₁, hPQ, rfl, rfl⟩, hsimQ'⟩
    exact BarbSim.of_structCong
      ((hcong1.trans hcong2).trans (StructCong.par_comm Q₁ (.rep (P.subst σ))))

/-! ### Lemmas 4.4, 4.5, and Theorem 4.1 (Context Lemma) -/

/-- `BarbPre'` is a precongruence. -/
theorem BarbPre'.isPrecongruence : IsPrecongruence BarbPre' := by
  refine isPrecongruence_of_compatible ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P R σ
    exact BarbSim.refl _
  · intro P Q S h₁ h₂ R σ
    exact (h₁ R σ).trans (h₂ R σ)
  · intro x y P Q hPQ R σ
    obtain ⟨w, hw⟩ := exists_freshName
      ((P.freeNames.erase y).image σ ∪ (Q.freeNames.erase y).image σ)
    have hwP : w ∉ (P.freeNames.erase y).image σ := fun hm ↦ hw (Finset.mem_union_left _ hm)
    have hwQ : w ∉ (Q.freeNames.erase y).image σ := fun hm ↦ hw (Finset.mem_union_right _ hm)
    rw [Proc.subst_inp_fresh hwP, Proc.subst_inp_fresh hwQ]
    exact barbSim_inp_subst_par hPQ
  · intro x y P Q hPQ R σ
    rw [Proc.subst_out, Proc.subst_out]
    exact barbSim_out_subst_par hPQ
  · intro P P' Q Q' hP hQ R σ
    rw [Proc.subst_par, Proc.subst_par]
    have c1 : StructCong (.par (.par (P.subst σ) (Q.subst σ)) R)
        (.par (P.subst σ) (.par (Q.subst σ) R)) :=
      StructCong.symm (StructCong.par_assoc _ _ _)
    have s1 : BarbSim (.par (P.subst σ) (.par (Q.subst σ) R))
        (.par (P'.subst σ) (.par (Q.subst σ) R)) := hP (.par (Q.subst σ) R) σ
    have c2 : StructCong (.par (P'.subst σ) (.par (Q.subst σ) R))
        (.par (Q.subst σ) (.par (P'.subst σ) R)) :=
      (StructCong.par_assoc _ _ _).trans <|
        (StructCong.par_left R (StructCong.par_comm _ _)).trans
          (StructCong.symm (StructCong.par_assoc _ _ _))
    have s2 : BarbSim (.par (Q.subst σ) (.par (P'.subst σ) R))
        (.par (Q'.subst σ) (.par (P'.subst σ) R)) := hQ (.par (P'.subst σ) R) σ
    have c3 : StructCong (.par (Q'.subst σ) (.par (P'.subst σ) R))
        (.par (.par (P'.subst σ) (Q'.subst σ)) R) :=
      (StructCong.par_assoc _ _ _).trans (StructCong.par_left R (StructCong.par_comm _ _))
    exact (((BarbSim.of_structCong c1).trans s1).trans
      ((BarbSim.of_structCong c2).trans s2)).trans (BarbSim.of_structCong c3)
  · intro x P Q hPQ R σ
    obtain ⟨w, hw⟩ := exists_freshName
      ((P.freeNames.erase x).image σ ∪ (Q.freeNames.erase x).image σ ∪ R.freeNames)
    have hwP : w ∉ (P.freeNames.erase x).image σ :=
      fun hm ↦ hw (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hwQ : w ∉ (Q.freeNames.erase x).image σ :=
      fun hm ↦ hw (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hwR : w ∉ R.freeNames := fun hm ↦ hw (Finset.mem_union_right _ hm)
    rw [Proc.subst_res_fresh hwP, Proc.subst_res_fresh hwQ]
    have h1 := BarbSim.of_structCong (StructCong.ext_par w (P.subst (σ.update x w)) R hwR)
    have h2 := BarbSim.res w (hPQ R (σ.update x w))
    have h3 := BarbSim.of_structCong
      (StructCong.symm (StructCong.ext_par w (Q.subst (σ.update x w)) R hwR))
    exact (h1.trans h2).trans h3
  · intro P Q hPQ R σ
    rw [Proc.subst_rep, Proc.subst_rep]
    exact barbSim_rep_subst_par hPQ

/-- `BarbPre'` is included in the largest precongruence included in strong barbed similarity. -/
theorem BarbPre'.to_largestPrecong {P Q : Proc} (h : BarbPre' P Q) :
    LargestPrecongInBarbSim P Q :=
  ⟨BarbPre', BarbPre'.isPrecongruence, fun _ _ h' ↦ h'.to_barbSim, h⟩

/-- Context Lemma: if `Pσ | R \dot{\lesssim} Qσ | R` for all processes `R` and finite-support
simultaneous substitutions `σ`, then `P` and `Q` are strongly barbed precongruent (`C[P]
\dot{\lesssim} C[Q]` for all contexts `C`). -/
theorem context_lemma {P Q : Proc} (h : BarbPre' P Q) : BarbPrecong P Q :=
  (barbPrecong_iff_largestPrecong P Q).mpr h.to_largestPrecong

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness for `context_lemma`: two syntactically distinct
processes with replication (`!(\bar{0}1.\mathbf{0})` and
`\bar{0}1.\mathbf{0} | !(\bar{0}1.\mathbf{0})`) satisfy `BarbPre'` and hence `BarbPrecong`. -/
theorem context_lemma_rep_witness :
    ∃ P Q : Proc, P ≠ Q ∧ BarbPre' P Q ∧ BarbPrecong P Q := by
  let A : Proc := .out 0 1 .zero
  let P : Proc := .rep A
  let Q : Proc := .par A (.rep A)
  have hne : P ≠ Q := fun h ↦ Proc.par_ne_rep A (.rep A) A h.symm
  have hpre' : BarbPre' P Q := by
    intro R σ
    exact BarbSim.of_structCong
      (StructCong.par_left R ((StructCong.rep_unfold A).subst σ))
  exact ⟨P, Q, hne, hpre', context_lemma hpre'⟩

end Papers.arxiv_2607_12652.PiCalculus
