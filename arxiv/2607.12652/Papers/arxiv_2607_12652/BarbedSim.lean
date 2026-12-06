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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2607_12652.Harmony

/-!
# Barbs, Strong Barbed Similarity, Up-To Technique, and Barbed Precongruence (`arXiv:2607.12652v1`)

This module formalizes Section 3 of Trogni, Cecilia, and Momigliano (*Barbed Similarity for the
$\pi$-Calculus in Beluga: A Case Study in Coinductive Reasoning*, `arXiv:2607.12652v1`,
`sections/barbsim.tex`): structural and LTS observability predicates (barbs), their equivalence
(Lemma 3.1), contextual preservation of barbs (Lemma 3.2), coinductive strong barbed similarity
(proved equal to the greatest fixed point `OrderHom.gfp barbSimOp`), its properties (Lemma 3.3),
strong barbed simulation up to $\dot{\lesssim}$, the counterexample showing that strong barbed
similarity is not contextually closed, and strong barbed precongruence (Lemma 3.4).

## Main declarations

- `PiCalculus.resList`, `PiCalculus.StructBarbIn`, `PiCalculus.StructBarbOut`: structural
  observability predicates (`def:barb_one`).
- `PiCalculus.BarbIn`, `PiCalculus.BarbOut`: LTS observability predicates (`def:barb_two`).
- `PiCalculus.structBarbIn_iff_barbIn`, `PiCalculus.structBarbOut_iff_barbOut`: Lemma 3.1
  (`le:barb_equiv`).
- `PiCalculus.barbIn_ctx`, `PiCalculus.barbOut_ctx`: Lemma 3.2 (`le:barbs_ctx`).
- `PiCalculus.IsBarbSim`, `PiCalculus.BarbSim`, `PiCalculus.barbSimOp`,
  `PiCalculus.barbSim_eq_gfp`: strong barbed simulation and greatest-fixed-point strong barbed
  similarity.
- `PiCalculus.BarbSim.refl`, `PiCalculus.BarbSim.trans`, `PiCalculus.BarbSim.inp`,
  `PiCalculus.BarbSim.out`, `PiCalculus.BarbSim.res`, `PiCalculus.BarbSim.of_structCong`:
  Lemma 3.3 (`le:barbsim`).
- `PiCalculus.IsBarbSimUpTo`, `PiCalculus.BarbSimUpTo`, `PiCalculus.barbSimUpTo_iff_barbSim`:
  strong barbed similarity up to $\dot{\lesssim}$ and coincidence with $\dot{\lesssim}$.
- `PiCalculus.barbSim_not_contextual`: counterexample showing $\dot{\lesssim}$ is not preserved
  by parallel composition (`barbsim.tex`, Section 3.1).
- `PiCalculus.BarbPrecong`, `PiCalculus.LargestPrecongInBarbSim`,
  `PiCalculus.BarbPrecong.isPrecongruence`, `PiCalculus.BarbPrecong.largest`,
  `PiCalculus.barbPrecong_iff_largestPrecong`, `PiCalculus.BarbPrecong.of_structCong`:
  strong barbed precongruence and Lemma 3.4 (`lem:larg_precong`).

## Source correspondence

Corresponds to `sections/barbsim.tex` (Section 3):
- Structural vs LTS barbs (`def:barb_one`, `def:barb_two`): `StructBarbIn`/`StructBarbOut`,
  `BarbIn`/`BarbOut`.
- Lemma 3.1 (`le:barb_equiv`): `structBarbIn_iff_barbIn`, `structBarbOut_iff_barbOut`.
- Lemma 3.2 (`le:barbs_ctx`): `barbIn_ctx`, `barbOut_ctx`.
- Strong barbed simulation / similarity (`fig:barb_sim`): `IsBarbSim`, `BarbSim`,
  `barbSim_eq_gfp`.
- Lemma 3.3 (`le:barbsim`, items 1–3): `BarbSim.refl`, `BarbSim.trans`, `BarbSim.inp`,
  `BarbSim.out`, `BarbSim.res`, `BarbSim.of_structCong`.
- Strong barbed similarity up to $\dot{\lesssim}$: `IsBarbSimUpTo`, `BarbSimUpTo`,
  `barbSimUpTo_iff_barbSim`.
- Non-contextual-closure example (`barbsim.tex`, Section 3.1): `barbSim_not_contextual`.
- Strong barbed precongruence & Lemma 3.4 (`lem:larg_precong`, items 1–5): `BarbPrecong`,
  `BarbPrecong.refl`, `BarbPrecong.trans`, `BarbPrecong.to_barbSim`,
  `BarbPrecong.isPrecongruence`, `BarbPrecong.largest`, `barbPrecong_iff_largestPrecong`,
  `BarbPrecong.of_structCong`.
-/

public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-! ### Structural and LTS Barbs (Definitions i and ii) -/

/-- Nested restriction telescope `(\nu z_1)...(\nu z_n) P`. -/
@[expose] def resList (zs : List Name) (P : Proc) : Proc :=
  zs.foldr Proc.res P

@[simp]
lemma resList_nil (P : Proc) : resList [] P = P := rfl

@[simp]
lemma resList_cons (z : Name) (zs : List Name) (P : Proc) :
    resList (z :: zs) P = .res z (resList zs P) := rfl

lemma resList_swap (a b : Name) (zs : List Name) (P : Proc) :
    (resList zs P).swap a b = resList (zs.map (Equiv.swap a b)) (P.swap a b) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [ih]

lemma StructCong.resList {P Q : Proc} (zs : List Name) (h : StructCong P Q) :
    StructCong (Papers.arxiv_2607_12652.PiCalculus.resList zs P)
      (Papers.arxiv_2607_12652.PiCalculus.resList zs Q) := by
  induction zs with
  | nil => exact h
  | cons z zs ih => exact StructCong.res z ih

/-- Structural input barb:
`P ≡ (\nu z_1)...(\nu z_n)(x(y).Q | R)` with `x ∉ {z_1, ..., z_n}`. -/
@[expose] def StructBarbIn (P : Proc) (x : Name) : Prop :=
  ∃ (zs : List Name) (y : Name) (Q R : Proc),
    x ∉ zs ∧ StructCong P (resList zs (.par (.inp x y Q) R))

lemma structBarbIn_def (P : Proc) (x : Name) :
    StructBarbIn P x =
      ∃ (zs : List Name) (y : Name) (Q R : Proc),
        x ∉ zs ∧ StructCong P (resList zs (.par (.inp x y Q) R)) := rfl

/-- Structural output barb:
`P ≡ (\nu z_1)...(\nu z_n)(\bar{x}y.Q | R)` with `x ∉ {z_1, ..., z_n}`. -/
@[expose] def StructBarbOut (P : Proc) (x : Name) : Prop :=
  ∃ (zs : List Name) (y : Name) (Q R : Proc),
    x ∉ zs ∧ StructCong P (resList zs (.par (.out x y Q) R))

lemma structBarbOut_def (P : Proc) (x : Name) :
    StructBarbOut P x =
      ∃ (zs : List Name) (y : Name) (Q R : Proc),
        x ∉ zs ∧ StructCong P (resList zs (.par (.out x y Q) R)) := rfl

/-- LTS input barb: `P --[x(z)]--> P'` for some `z, P'`. -/
@[expose] def BarbIn (P : Proc) (x : Name) : Prop :=
  ∃ z P', Step P (.inp x z) P'

lemma barbIn_def (P : Proc) (x : Name) :
    BarbIn P x = ∃ z P', Step P (.inp x z) P' := rfl

/-- LTS output barb:
`P --[\bar{x}y]--> P'` or `P --[\bar{x}(z)]--> P'` for some `y, z, P'`. -/
@[expose] def BarbOut (P : Proc) (x : Name) : Prop :=
  (∃ y P', Step P (.out x y) P') ∨ (∃ z P', Step P (.bout x z) P')

lemma barbOut_def (P : Proc) (x : Name) :
    BarbOut P x = ((∃ y P', Step P (.out x y) P') ∨ (∃ z P', Step P (.bout x z) P')) := rfl

lemma BarbIn.structCong {P Q : Proc} {x : Name} (hcong : StructCong P Q) (h : BarbIn P x) :
    BarbIn Q x := by
  rcases h with ⟨z, P', hstep⟩
  obtain ⟨Q', hQ, _⟩ := structCong_step_left hcong hstep
  exact ⟨z, Q', hQ⟩

lemma BarbOut.structCong {P Q : Proc} {x : Name} (hcong : StructCong P Q) (h : BarbOut P x) :
    BarbOut Q x := by
  rcases h with ⟨y, P', hstep⟩ | ⟨z, P', hstep⟩
  · obtain ⟨Q', hQ, _⟩ := structCong_step_left hcong hstep
    exact Or.inl ⟨y, Q', hQ⟩
  · obtain ⟨Q', hQ, _⟩ := structCong_step_left hcong hstep
    exact Or.inr ⟨z, Q', hQ⟩

lemma BarbIn.res_of_ne {P : Proc} {x w : Name} (hwx : w ≠ x) (h : BarbIn P x) :
    BarbIn (.res w P) x := by
  rcases h with ⟨z, P', hstep⟩
  obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ {w, x})
  have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
  have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
  have hstep' := hstep.rename_inp huP
  exact ⟨u, .res w (P'.swap z u), Step.res w hstep' (by simp [hwx, Ne.symm huw])⟩

lemma BarbOut.res_of_ne {P : Proc} {x w : Name} (hwx : w ≠ x) (h : BarbOut P x) :
    BarbOut (.res w P) x := by
  rcases h with ⟨y, P', hstep⟩ | ⟨z, P', hstep⟩
  · rcases step_res_of_out hstep hwx with ⟨rfl, hopen⟩ | ⟨_, hres⟩
    · exact Or.inr ⟨w, P', hopen⟩
    · exact Or.inl ⟨y, .res w P', hres⟩
  · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ {w, x})
    have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
    have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
    have hstep' := hstep.rename_bout huP
    exact Or.inr ⟨u, .res w (P'.swap z u), Step.res w hstep' (by simp [hwx, Ne.symm huw])⟩

/-! ### Lemma 3.1 (`le:barb_equiv`): Equivalence of Structural and LTS Barbs -/

private lemma structBarbIn_of_structCong {P Q : Proc} {x : Name}
    (hcong : StructCong P Q) (h : StructBarbIn Q x) : StructBarbIn P x := by
  rcases h with ⟨zs, y, A, B, hxz, hQ⟩
  exact ⟨zs, y, A, B, hxz, hcong.trans hQ⟩

private lemma structBarbOut_of_structCong {P Q : Proc} {x : Name}
    (hcong : StructCong P Q) (h : StructBarbOut Q x) : StructBarbOut P x := by
  rcases h with ⟨zs, y, A, B, hxz, hQ⟩
  exact ⟨zs, y, A, B, hxz, hcong.trans hQ⟩

private lemma structBarbIn_par_left_aux :
    ∀ n (zs : List Name) (y : Name) (A B Q : Proc) (x : Name),
      zs.length = n → x ∉ zs →
      StructBarbIn (.par (resList zs (.par (.inp x y A) B)) Q) x
  | 0, [], y, A, B, Q, x, _, _ =>
      ⟨[], y, A, .par B Q, by simp, StructCong.symm (StructCong.par_assoc _ B Q)⟩
  | n + 1, w :: ws, y, A, B, Q, x, hlen, hxz => by
      simp only [List.mem_cons, not_or] at hxz
      rcases hxz with ⟨hxw, hxws⟩
      set T := resList ws (.par (.inp x y A) B)
      obtain ⟨u, hu⟩ := exists_freshName (T.freeNames ∪ Q.freeNames ∪ {x, w})
      have huT : u ∉ T.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      have hux : u ≠ x := fun hm ↦ hu (by simp [hm])
      have hres_eq : Proc.res w T = Proc.res u (T.swap w u) :=
        Proc.res_eq_res_iff.mpr ⟨Or.inr huT, rfl⟩
      have hTsw : T.swap w u =
          resList (ws.map (Equiv.swap w u))
            (.par (.inp x (Equiv.swap w u y) (A.swap w u)) (B.swap w u)) := by
        simp only [T, resList_swap, Proc.swap_par, Proc.swap_inp,
          Equiv.swap_apply_of_ne_of_ne hxw (Ne.symm hux)]
      have hxws' : x ∉ ws.map (Equiv.swap w u) := by
        intro hm
        rcases List.mem_map.mp hm with ⟨v, hv, hveq⟩
        have hvx : v = x := by
          have := congrArg (Equiv.swap w u) hveq
          simpa [Equiv.swap_apply_of_ne_of_ne hxw (Ne.symm hux)] using this
        exact hxws (hvx ▸ hv)
      have hih := structBarbIn_par_left_aux n (ws.map (Equiv.swap w u))
        (Equiv.swap w u y) (A.swap w u) (B.swap w u) Q x
        (by simpa using hlen) hxws'
      rcases hih with ⟨zs', y', A', B', hxz', hcong⟩
      refine ⟨u :: zs', y', A', B', by simp [Ne.symm hux, hxz'], ?_⟩
      change StructCong (.par (.res w T) Q) (.res u (resList zs' (.par (.inp x y' A') B')))
      rw [hres_eq]
      refine (StructCong.ext_par u (T.swap w u) Q huQ).trans (StructCong.res u ?_)
      rw [hTsw]
      exact hcong

private lemma structBarbIn_par_left {P Q : Proc} {x : Name} (h : StructBarbIn P x) :
    StructBarbIn (.par P Q) x := by
  rcases h with ⟨zs, y, A, B, hxz, hP⟩
  exact structBarbIn_of_structCong (StructCong.par_left Q hP)
    (structBarbIn_par_left_aux zs.length zs y A B Q x rfl hxz)

private lemma structBarbOut_par_left_aux :
    ∀ n (zs : List Name) (y : Name) (A B Q : Proc) (x : Name),
      zs.length = n → x ∉ zs →
      StructBarbOut (.par (resList zs (.par (.out x y A) B)) Q) x
  | 0, [], y, A, B, Q, x, _, _ =>
      ⟨[], y, A, .par B Q, by simp, StructCong.symm (StructCong.par_assoc _ B Q)⟩
  | n + 1, w :: ws, y, A, B, Q, x, hlen, hxz => by
      simp only [List.mem_cons, not_or] at hxz
      rcases hxz with ⟨hxw, hxws⟩
      set T := resList ws (.par (.out x y A) B)
      obtain ⟨u, hu⟩ := exists_freshName (T.freeNames ∪ Q.freeNames ∪ {x, w})
      have huT : u ∉ T.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      have hux : u ≠ x := fun hm ↦ hu (by simp [hm])
      have hres_eq : Proc.res w T = Proc.res u (T.swap w u) :=
        Proc.res_eq_res_iff.mpr ⟨Or.inr huT, rfl⟩
      have hTsw : T.swap w u =
          resList (ws.map (Equiv.swap w u))
            (.par (.out x (Equiv.swap w u y) (A.swap w u)) (B.swap w u)) := by
        simp only [T, resList_swap, Proc.swap_par, Proc.swap_out,
          Equiv.swap_apply_of_ne_of_ne hxw (Ne.symm hux)]
      have hxws' : x ∉ ws.map (Equiv.swap w u) := by
        intro hm
        rcases List.mem_map.mp hm with ⟨v, hv, hveq⟩
        have hvx : v = x := by
          have := congrArg (Equiv.swap w u) hveq
          simpa [Equiv.swap_apply_of_ne_of_ne hxw (Ne.symm hux)] using this
        exact hxws (hvx ▸ hv)
      have hih := structBarbOut_par_left_aux n (ws.map (Equiv.swap w u))
        (Equiv.swap w u y) (A.swap w u) (B.swap w u) Q x
        (by simpa using hlen) hxws'
      rcases hih with ⟨zs', y', A', B', hxz', hcong⟩
      refine ⟨u :: zs', y', A', B', by simp [Ne.symm hux, hxz'], ?_⟩
      change StructCong (.par (.res w T) Q) (.res u (resList zs' (.par (.out x y' A') B')))
      rw [hres_eq]
      refine (StructCong.ext_par u (T.swap w u) Q huQ).trans (StructCong.res u ?_)
      rw [hTsw]
      exact hcong

private lemma structBarbOut_par_left {P Q : Proc} {x : Name} (h : StructBarbOut P x) :
    StructBarbOut (.par P Q) x := by
  rcases h with ⟨zs, y, A, B, hxz, hP⟩
  exact structBarbOut_of_structCong (StructCong.par_left Q hP)
    (structBarbOut_par_left_aux zs.length zs y A B Q x rfl hxz)

private lemma structBarbIn_of_step {P P' : Proc} {α : Action} (h : Step P α P') :
    ∀ x z, α = .inp x z → StructBarbIn P x := by
  induction h with
  | inp x z P _ =>
      rintro x' z' hEq
      cases hEq
      exact ⟨[], z, P, .zero, by simp, StructCong.symm (StructCong.par_unit _)⟩
  | out => intro _ _ hEq; cases hEq
  | parL Q _ _ ih =>
      intro x z hEq
      exact structBarbIn_par_left (ih x z hEq)
  | parR P _ _ ih =>
      intro x z hEq
      exact structBarbIn_of_structCong (StructCong.par_comm P _)
        (structBarbIn_par_left (ih x z hEq))
  | comL => intro _ _ hEq; cases hEq
  | comR => intro _ _ hEq; cases hEq
  | res w _ hw ih =>
      intro x z hEq
      subst hEq
      have hwx : w ≠ x := fun heq ↦ hw (heq ▸ by simp)
      rcases ih x z rfl with ⟨zs, y, A, B, hxz, hcong⟩
      exact ⟨w :: zs, y, A, B, by simp [Ne.symm hwx, hxz], StructCong.res w hcong⟩
  | openOut => intro _ _ hEq; cases hEq
  | closeL => intro _ _ hEq; cases hEq
  | closeR => intro _ _ hEq; cases hEq
  | rep _ ih =>
      intro x z hEq
      exact structBarbIn_of_structCong (StructCong.rep_unfold _)
        (structBarbIn_par_left (ih x z hEq))
  | repCom => intro _ _ hEq; cases hEq
  | repClose => intro _ _ hEq; cases hEq

private lemma structBarbOut_of_step {P P' : Proc} {α : Action} (h : Step P α P') :
    ∀ x, (∃ y, α = .out x y) ∨ (∃ z, α = .bout x z) → StructBarbOut P x := by
  induction h with
  | inp => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | out x y P =>
      rintro x' (⟨y', hEq⟩ | ⟨z', hEq⟩)
      · cases hEq
        exact ⟨[], y, P, .zero, by simp, StructCong.symm (StructCong.par_unit _)⟩
      · cases hEq
  | parL Q _ _ ih =>
      intro x hα
      exact structBarbOut_par_left (ih x hα)
  | parR P _ _ ih =>
      intro x hα
      exact structBarbOut_of_structCong (StructCong.par_comm P _)
        (structBarbOut_par_left (ih x hα))
  | comL => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | comR => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | res w _ hw ih =>
      intro x hα
      have hwx : w ≠ x := by
        rcases hα with ⟨y, rfl⟩ | ⟨z, rfl⟩ <;> exact fun heq ↦ hw (heq ▸ by simp)
      rcases ih x hα with ⟨zs, y, A, B, hxz, hcong⟩
      exact ⟨w :: zs, y, A, B, by simp [Ne.symm hwx, hxz], StructCong.res w hcong⟩
  | openOut _ hzx ih =>
      rintro x' (⟨_, hEq⟩ | ⟨_, hEq⟩)
      · cases hEq
      · cases hEq
        rcases ih _ (Or.inl ⟨_, rfl⟩) with ⟨zs, y, A, B, hxz, hcong⟩
        exact ⟨_ :: zs, y, A, B, by simp [Ne.symm hzx, hxz], StructCong.res _ hcong⟩
  | closeL => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | closeR => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | rep _ ih =>
      intro x hα
      exact structBarbOut_of_structCong (StructCong.rep_unfold _)
        (structBarbOut_par_left (ih x hα))
  | repCom => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
  | repClose => rintro _ (⟨_, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq

/-- Equivalence of structural and LTS input barbs. -/
theorem structBarbIn_iff_barbIn (P : Proc) (x : Name) : StructBarbIn P x ↔ BarbIn P x := by
  constructor
  · rintro ⟨zs, y, Q, R, hxz, hcong⟩
    have hbase : BarbIn (.par (.inp x y Q) R) x := by
      obtain ⟨z, hz⟩ := exists_freshName (Q.freeNames ∪ R.freeNames ∪ {x})
      have hzx : z ≠ x := fun hm ↦ hz (by simp [hm])
      have hzQ : z ∉ Q.freeNames := fun hm ↦ hz (by simp [hm])
      have hzR : z ∉ R.freeNames := fun hm ↦ hz (by simp [hm])
      exact ⟨z, .par (Q.swap y z) R,
        Step.parL R (Step.inp_alpha_step hzx (Or.inr hzQ)) (by simp [hzR])⟩
    have hres : ∀ ws, x ∉ ws → BarbIn (resList ws (.par (.inp x y Q) R)) x := by
      intro ws
      induction ws with
      | nil => intro _; exact hbase
      | cons w ws ih =>
          intro hnot
          simp only [List.mem_cons, not_or] at hnot
          exact (ih hnot.2).res_of_ne (Ne.symm hnot.1)
    exact (hres zs hxz).structCong hcong.symm
  · rintro ⟨z, P', hstep⟩
    exact structBarbIn_of_step hstep x z rfl

/-- Equivalence of structural and LTS output barbs. -/
theorem structBarbOut_iff_barbOut (P : Proc) (x : Name) : StructBarbOut P x ↔ BarbOut P x := by
  constructor
  · rintro ⟨zs, y, Q, R, hxz, hcong⟩
    have hbase : BarbOut (.par (.out x y Q) R) x :=
      Or.inl ⟨y, .par Q R, Step.parL R (Step.out x y Q) (by simp)⟩
    have hres : ∀ ws, x ∉ ws → BarbOut (resList ws (.par (.out x y Q) R)) x := by
      intro ws
      induction ws with
      | nil => intro _; exact hbase
      | cons w ws ih =>
          intro hnot
          simp only [List.mem_cons, not_or] at hnot
          exact (ih hnot.2).res_of_ne (Ne.symm hnot.1)
    exact (hres zs hxz).structCong hcong.symm
  · rintro (⟨y, P', hstep⟩ | ⟨z, P', hstep⟩)
    · exact structBarbOut_of_step hstep x (Or.inl ⟨y, rfl⟩)
    · exact structBarbOut_of_step hstep x (Or.inr ⟨z, rfl⟩)

/-! ### Lemma 3.2 (`le:barbs_ctx`): Barbs Are Preserved by Contexts -/

lemma barbIn_inp_iff (a y x : Name) (P : Proc) : BarbIn (.inp a y P) x ↔ x = a := by
  constructor
  · rintro ⟨z, P', hstep⟩
    rcases hstep.inv_inp with ⟨_, hEq, _, _, _⟩
    cases hEq; rfl
  · rintro rfl
    exact Step.exists_inp x y P

lemma barbIn_out_iff (a y x : Name) (P : Proc) : ¬ BarbIn (.out a y P) x := by
  rintro ⟨_, _, hstep⟩
  cases hstep.inv_out.1

lemma barbOut_inp_iff (a y x : Name) (P : Proc) : ¬ BarbOut (.inp a y P) x := by
  rintro (⟨_, _, hstep⟩ | ⟨_, _, hstep⟩) <;>
    rcases hstep.inv_inp with ⟨_, hEq, _, _, _⟩ <;> cases hEq

lemma barbOut_out_iff (a y x : Name) (P : Proc) : BarbOut (.out a y P) x ↔ x = a := by
  constructor
  · rintro (⟨_, _, hstep⟩ | ⟨_, _, hstep⟩)
    · cases hstep.inv_out.1; rfl
    · cases hstep.inv_out.1
  · rintro rfl
    exact Or.inl ⟨y, P, Step.out x y P⟩

lemma barbIn_par_iff (P Q : Proc) (x : Name) :
    BarbIn (.par P Q) x ↔ BarbIn P x ∨ BarbIn Q x := by
  constructor
  · rintro ⟨z, R, hstep⟩
    rcases hstep.inv_par with
      ⟨P', hP, _, _⟩ | ⟨Q', hQ, _, _⟩ |
      ⟨_, _, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, _, hEq, _, _, _⟩ |
      ⟨_, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, hEq, _, _, _⟩
    · exact Or.inl ⟨z, P', hP⟩
    · exact Or.inr ⟨z, Q', hQ⟩
    · cases hEq
    · cases hEq
    · cases hEq
    · cases hEq
  · rintro (⟨z, P', hP⟩ | ⟨z, Q', hQ⟩)
    · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      exact ⟨u, .par (P'.swap z u) Q, Step.parL Q (hP.rename_inp huP) (by simp [huQ])⟩
    · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      exact ⟨u, .par P (Q'.swap z u), Step.parR P (hQ.rename_inp huQ) (by simp [huP])⟩

lemma barbOut_par_iff (P Q : Proc) (x : Name) :
    BarbOut (.par P Q) x ↔ BarbOut P x ∨ BarbOut Q x := by
  constructor
  · rintro (⟨y, R, hstep⟩ | ⟨z, R, hstep⟩)
    · rcases hstep.inv_par with
        ⟨P', hP, _, _⟩ | ⟨Q', hQ, _, _⟩ |
        ⟨_, _, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, _, hEq, _, _, _⟩ |
        ⟨_, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, hEq, _, _, _⟩
      · exact Or.inl (Or.inl ⟨y, P', hP⟩)
      · exact Or.inr (Or.inl ⟨y, Q', hQ⟩)
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq
    · rcases hstep.inv_par with
        ⟨P', hP, _, _⟩ | ⟨Q', hQ, _, _⟩ |
        ⟨_, _, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, _, hEq, _, _, _⟩ |
        ⟨_, _, _, _, hEq, _, _, _⟩ | ⟨_, _, _, _, hEq, _, _, _⟩
      · exact Or.inl (Or.inr ⟨z, P', hP⟩)
      · exact Or.inr (Or.inr ⟨z, Q', hQ⟩)
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq
  · rintro ((⟨y, P', hP⟩ | ⟨z, P', hP⟩) | (⟨y, Q', hQ⟩ | ⟨z, Q', hQ⟩))
    · exact Or.inl ⟨y, .par P' Q, Step.parL Q hP (by simp)⟩
    · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      exact Or.inr ⟨u, .par (P'.swap z u) Q, Step.parL Q (hP.rename_bout huP) (by simp [huQ])⟩
    · exact Or.inl ⟨y, .par P Q', Step.parR P hQ (by simp)⟩
    · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ Q.freeNames)
      have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
      have huQ : u ∉ Q.freeNames := fun hm ↦ hu (by simp [hm])
      exact Or.inr ⟨u, .par P (Q'.swap z u), Step.parR P (hQ.rename_bout huQ) (by simp [huP])⟩

lemma barbIn_res_iff (w x : Name) (P : Proc) :
    BarbIn (.res w P) x ↔ w ≠ x ∧ BarbIn P x := by
  constructor
  · rintro ⟨z, R, hstep⟩
    have hwx : w ≠ x := by
      rintro rfl
      have hm := hstep.freeNames_action_subset (by simp : w ∈ (Action.inp w z).freeNames)
      simp at hm
    obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ {w})
    have huP : u ∉ P.freeNames := fun hm ↦ hu (by simp [hm])
    have huw : u ≠ w := fun hm ↦ hu (by simp [hm])
    have hstep' := hstep.rename_inp (w := u) (by simp [huP])
    rcases hstep'.inv_res_inp_of_ne (Ne.symm huw) with ⟨_, P', hP', _⟩
    exact ⟨hwx, u, P', hP'⟩
  · rintro ⟨hwx, h⟩
    exact h.res_of_ne hwx

lemma barbOut_res_iff (w x : Name) (P : Proc) :
    BarbOut (.res w P) x ↔ w ≠ x ∧ BarbOut P x := by
  constructor
  · rintro (⟨y, R, hstep⟩ | ⟨z, R, hstep⟩)
    · rcases hstep.inv_res_out with ⟨hwx, _, P', hP', _⟩
      exact ⟨hwx, Or.inl ⟨y, P', hP'⟩⟩
    · have hwx : w ≠ x := by
        rintro rfl
        have hm := hstep.freeNames_action_subset (by simp : w ∈ (Action.bout w z).freeNames)
        simp at hm
      refine ⟨hwx, ?_⟩
      rcases hstep.inv_res with ⟨v, P', hv, _, h1, _⟩ | ⟨a, z', hEq, hza, _, h1⟩
      · have hvx : v ≠ x := fun heq ↦ hv (heq ▸ by simp)
        have hsw := h1.swap w v
        rw [Proc.swap_swap, Action.swap_bout,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hvx)] at hsw
        exact Or.inr ⟨Equiv.swap w v z, P'.swap w v, hsw⟩
      · cases hEq
        have hsw := h1.swap w z
        rw [Proc.swap_swap, Action.swap_out,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hza),
          Equiv.swap_apply_right] at hsw
        exact Or.inl ⟨w, R.swap w z, hsw⟩
  · rintro ⟨hwx, h⟩
    exact h.res_of_ne hwx

lemma barbIn_rep_iff (P : Proc) (x : Name) : BarbIn (.rep P) x ↔ BarbIn P x := by
  constructor
  · rintro ⟨z, R, hstep⟩
    rcases hstep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP', _⟩
    exact ⟨z, P', hP'⟩
  · rintro ⟨z, P', hP'⟩
    exact ⟨z, .par P' (.rep P), Step.rep hP'⟩

lemma barbOut_rep_iff (P : Proc) (x : Name) : BarbOut (.rep P) x ↔ BarbOut P x := by
  constructor
  · rintro (⟨y, R, hstep⟩ | ⟨z, R, hstep⟩)
    · rcases hstep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP', _⟩
      exact Or.inl ⟨y, P', hP'⟩
    · rcases hstep.inv_rep_of_ne_tau (fun h ↦ by cases h) with ⟨P', hP', _⟩
      exact Or.inr ⟨z, P', hP'⟩
  · rintro (⟨y, P', hP'⟩ | ⟨z, P', hP'⟩)
    · exact Or.inl ⟨y, .par P' (.rep P), Step.rep hP'⟩
    · exact Or.inr ⟨z, .par P' (.rep P), Step.rep hP'⟩

/-- Contextual preservation of input barbs: if `P ↓_x → Q ↓_x` and `PCtx P C_P Q C_Q`, then
`C_P ↓_x → C_Q ↓_x`. -/
theorem barbIn_ctx {P Q C_P C_Q : Proc} {x : Name}
    (h : BarbIn P x → BarbIn Q x) (hC : PCtx P C_P Q C_Q) :
    BarbIn C_P x → BarbIn C_Q x := by
  rcases hC with ⟨C, rfl, rfl⟩
  induction C with
  | hole => exact h
  | inp a y C _ => simp [barbIn_inp_iff]
  | out a y C _ => intro hb; exact False.elim (barbIn_out_iff a y x _ hb)
  | parL C R ih =>
      simp only [ProcCtx.fill_parL, barbIn_par_iff]
      rintro (h1 | h2)
      · exact Or.inl (ih h1)
      · exact Or.inr h2
  | parR L C ih =>
      simp only [ProcCtx.fill_parR, barbIn_par_iff]
      rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (ih h2)
  | res w C ih =>
      simp only [ProcCtx.fill_res, barbIn_res_iff]
      rintro ⟨hwx, h1⟩
      exact ⟨hwx, ih h1⟩
  | rep C ih =>
      simp only [ProcCtx.fill_rep, barbIn_rep_iff]
      exact ih

/-- Contextual preservation of output barbs: if `P ↓_{\bar{x}} → Q ↓_{\bar{x}}` and
`((P, C_P), (Q, C_Q))`, then `C_P ↓_{\bar{x}} → C_Q ↓_{\bar{x}}`. -/
theorem barbOut_ctx {P Q C_P C_Q : Proc} {x : Name}
    (h : BarbOut P x → BarbOut Q x) (hC : PCtx P C_P Q C_Q) :
    BarbOut C_P x → BarbOut C_Q x := by
  rcases hC with ⟨C, rfl, rfl⟩
  induction C with
  | hole => exact h
  | inp a y C _ => intro hb; exact False.elim (barbOut_inp_iff a y x _ hb)
  | out a y C _ => simp [barbOut_out_iff]
  | parL C R ih =>
      simp only [ProcCtx.fill_parL, barbOut_par_iff]
      rintro (h1 | h2)
      · exact Or.inl (ih h1)
      · exact Or.inr h2
  | parR L C ih =>
      simp only [ProcCtx.fill_parR, barbOut_par_iff]
      rintro (h1 | h2)
      · exact Or.inl h1
      · exact Or.inr (ih h2)
  | res w C ih =>
      simp only [ProcCtx.fill_res, barbOut_res_iff]
      rintro ⟨hwx, h1⟩
      exact ⟨hwx, ih h1⟩
  | rep C ih =>
      simp only [ProcCtx.fill_rep, barbOut_rep_iff]
      exact ih

/-! ### Strong Barbed Simulation and Strong Barbed Similarity (`BarbSim`) -/

/-- Monotone functional whose post-fixed points are strong barbed simulations and whose greatest
fixed point is strong barbed similarity. -/
@[expose] def barbSimOp : (Proc → Proc → Prop) →o (Proc → Proc → Prop) where
  toFun R P Q :=
    (∀ x, BarbIn P x → BarbIn Q x) ∧
    (∀ x, BarbOut P x → BarbOut Q x) ∧
    (∀ P', Step P .tau P' → ∃ Q', Step Q .tau Q' ∧ R P' Q')
  monotone' _ _ hle _ _ h :=
    ⟨h.1, h.2.1, fun P' hstep ↦
      let ⟨Q', hQ', hR⟩ := h.2.2 P' hstep
      ⟨Q', hQ', hle P' Q' hR⟩⟩

/-- A binary relation `R` on processes is a *strong barbed simulation*
if it preserves input/output barbs and simulates internal (`τ`) transitions. -/
@[expose] def IsBarbSim (R : Proc → Proc → Prop) : Prop :=
  R ≤ barbSimOp R

lemma isBarbSim_iff (R : Proc → Proc → Prop) :
    IsBarbSim R ↔
      ∀ P Q, R P Q →
        (∀ x, BarbIn P x → BarbIn Q x) ∧
        (∀ x, BarbOut P x → BarbOut Q x) ∧
        (∀ P', Step P .tau P' → ∃ Q', Step Q .tau Q' ∧ R P' Q') := Iff.rfl

/-- *Strong barbed similarity* `P \dot{\lesssim} Q`:
the union of all strong barbed simulations (equivalently `OrderHom.gfp barbSimOp`). -/
@[expose] def BarbSim (P Q : Proc) : Prop :=
  ∃ R : Proc → Proc → Prop, IsBarbSim R ∧ R P Q

lemma barbSim_def (P Q : Proc) :
    BarbSim P Q = ∃ R : Proc → Proc → Prop, IsBarbSim R ∧ R P Q := rfl

/-- Coinductive characterization: `BarbSim` is the greatest fixed point of `barbSimOp`. -/
theorem barbSim_eq_gfp : BarbSim = OrderHom.gfp barbSimOp := by
  funext P Q
  apply propext
  constructor
  · rintro ⟨R, hR, hRPQ⟩
    exact OrderHom.le_gfp barbSimOp hR P Q hRPQ
  · intro hgfp
    refine ⟨OrderHom.gfp barbSimOp, ?_, hgfp⟩
    exact (OrderHom.map_gfp barbSimOp).ge

namespace BarbSim

lemma coind {R : Proc → Proc → Prop} (hR : IsBarbSim R) {P Q : Proc} (h : R P Q) :
    BarbSim P Q :=
  ⟨R, hR, h⟩

lemma isBarbSim : IsBarbSim BarbSim := by
  intro P Q h
  rcases h with ⟨R, hR, hRPQ⟩
  rcases hR P Q hRPQ with ⟨hIn, hOut, hTau⟩
  exact ⟨hIn, hOut, fun P' hstep ↦
    let ⟨Q', hQ', hR'⟩ := hTau P' hstep
    ⟨Q', hQ', ⟨R, hR, hR'⟩⟩⟩

lemma barbIn {P Q : Proc} (h : BarbSim P Q) {x : Name} (hb : BarbIn P x) : BarbIn Q x :=
  (isBarbSim P Q h).1 x hb

lemma barbOut {P Q : Proc} (h : BarbSim P Q) {x : Name} (hb : BarbOut P x) : BarbOut Q x :=
  (isBarbSim P Q h).2.1 x hb

lemma tau {P Q P' : Proc} (h : BarbSim P Q) (hstep : Step P .tau P') :
    ∃ Q', Step Q .tau Q' ∧ BarbSim P' Q' :=
  (isBarbSim P Q h).2.2 P' hstep

/-! ### Lemma 3.3 (`le:barbsim`): Properties of Strong Barbed Similarity -/

/-- Reflexivity of strong barbed similarity. -/
theorem refl (P : Proc) : BarbSim P P := by
  refine coind (R := Eq) ?_ rfl
  rintro A _ rfl
  exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun P' hstep ↦ ⟨P', hstep, rfl⟩⟩

/-- Transitivity of strong barbed similarity. -/
theorem trans {P Q S : Proc} (h₁ : BarbSim P Q) (h₂ : BarbSim Q S) : BarbSim P S := by
  refine coind (R := fun A C ↦ ∃ B, BarbSim A B ∧ BarbSim B C) ?_ ⟨Q, h₁, h₂⟩
  rintro A C ⟨B, hAB, hBC⟩
  refine ⟨fun x hb ↦ hBC.barbIn (hAB.barbIn hb),
    fun x hb ↦ hBC.barbOut (hAB.barbOut hb), fun A' hA' ↦ ?_⟩
  obtain ⟨B', hB', hAB'⟩ := hAB.tau hA'
  obtain ⟨C', hC', hBC'⟩ := hBC.tau hB'
  exact ⟨C', hC', B', hAB', hBC'⟩

/-- Any two input-prefixed processes with the same channel subject are strongly barbed similar
(generalizing preservation of strong barbed similarity under input prefixing). -/
theorem inp (x y : Name) (P Q : Proc) :
    BarbSim (.inp x y P) (.inp x y Q) := by
  refine coind (R := fun A B ↦ A = .inp x y P ∧ B = .inp x y Q) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun u hb ↦ (barbIn_inp_iff x y u Q).mpr ((barbIn_inp_iff x y u P).mp hb),
    fun u hb ↦ False.elim (barbOut_inp_iff x y u P hb), fun _ hstep ↦ ?_⟩
  rcases hstep.inv_inp with ⟨_, hEq, _, _, _⟩
  cases hEq

/-- Any two output-prefixed processes with the same channel subject are strongly barbed similar
(generalizing preservation of strong barbed similarity under output prefixing). -/
theorem out (x y : Name) (P Q : Proc) :
    BarbSim (.out x y P) (.out x y Q) := by
  refine coind (R := fun A B ↦ A = .out x y P ∧ B = .out x y Q) ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun u hb ↦ False.elim (barbIn_out_iff x y u P hb),
    fun u hb ↦ (barbOut_out_iff x y u Q).mpr ((barbOut_out_iff x y u P).mp hb), fun _ hstep ↦ ?_⟩
  cases hstep.inv_out.1

/-- Strong barbed similarity is preserved by name restriction. -/
theorem res (z : Name) {P Q : Proc} (h : BarbSim P Q) :
    BarbSim (.res z P) (.res z Q) := by
  refine coind (R := fun A B ↦ ∃ P₀ Q₀, A = .res z P₀ ∧ B = .res z Q₀ ∧ BarbSim P₀ Q₀) ?_
    ⟨P, Q, rfl, rfl, h⟩
  rintro _ _ ⟨P₀, Q₀, rfl, rfl, h0⟩
  refine ⟨fun x hb ↦ barbIn_ctx (fun hx ↦ h0.barbIn hx) (PCtx.res z (PCtx.hole P₀ Q₀)) hb,
    fun x hb ↦ barbOut_ctx (fun hx ↦ h0.barbOut hx) (PCtx.res z (PCtx.hole P₀ Q₀)) hb,
    fun R hstep ↦ ?_⟩
  rcases hstep.inv_res_tau with ⟨P', hP', rfl⟩
  obtain ⟨Q', hQ', hsim'⟩ := h0.tau hP'
  exact ⟨.res z Q', Step.res z hQ' (by simp), P', Q', rfl, rfl, hsim'⟩

/-- Structural congruence is included in strong barbed similarity (`P ≡ Q → P \dot{\lesssim} Q`). -/
theorem of_structCong {P Q : Proc} (h : StructCong P Q) : BarbSim P Q := by
  refine coind (R := StructCong) ?_ h
  intro A B hAB
  refine ⟨fun _ hb ↦ hb.structCong hAB, fun _ hb ↦ hb.structCong hAB, fun A' hA' ↦ ?_⟩
  exact structCong_step_left hAB hA'

end BarbSim

/-! ### Strong Barbed Simulation Up To `BarbSim` -/

/-- A binary relation `R` is a *strong barbed simulation up to* `\dot{\lesssim}`. -/
@[expose] def IsBarbSimUpTo (R : Proc → Proc → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ x, BarbIn P x → BarbIn Q x) ∧
    (∀ x, BarbOut P x → BarbOut Q x) ∧
    (∀ P', Step P .tau P' →
      ∃ Q' P₁ Q₁, Step Q .tau Q' ∧ BarbSim P' P₁ ∧ R P₁ Q₁ ∧ BarbSim Q₁ Q')

lemma isBarbSimUpTo_def (R : Proc → Proc → Prop) :
    IsBarbSimUpTo R =
      ∀ P Q, R P Q →
        (∀ x, BarbIn P x → BarbIn Q x) ∧
        (∀ x, BarbOut P x → BarbOut Q x) ∧
        (∀ P', Step P .tau P' →
          ∃ Q' P₁ Q₁, Step Q .tau Q' ∧ BarbSim P' P₁ ∧ R P₁ Q₁ ∧ BarbSim Q₁ Q') := rfl

/-- Strong barbed similarity up to `\dot{\lesssim}`: the union of all strong barbed simulations
up to `\dot{\lesssim}`. -/
@[expose] def BarbSimUpTo (P Q : Proc) : Prop :=
  ∃ R : Proc → Proc → Prop, IsBarbSimUpTo R ∧ R P Q

lemma barbSimUpTo_def (P Q : Proc) :
    BarbSimUpTo P Q = ∃ R : Proc → Proc → Prop, IsBarbSimUpTo R ∧ R P Q := rfl

/-- Up-to soundness: every strong barbed simulation up to `\dot{\lesssim}` is included in
`\dot{\lesssim}`. -/
theorem BarbSim.of_upTo {R : Proc → Proc → Prop} (hR : IsBarbSimUpTo R) {P Q : Proc}
    (h : R P Q) : BarbSim P Q := by
  let S : Proc → Proc → Prop := fun A B ↦ ∃ A₁ B₁, BarbSim A A₁ ∧ R A₁ B₁ ∧ BarbSim B₁ B
  refine BarbSim.coind (R := S) ?_ ⟨P, Q, BarbSim.refl P, h, BarbSim.refl Q⟩
  rintro A B ⟨A₁, B₁, hAA₁, hA₁B₁, hB₁B⟩
  rcases hR A₁ B₁ hA₁B₁ with ⟨hIn, hOut, hTau⟩
  refine ⟨fun x hb ↦ hB₁B.barbIn (hIn x (hAA₁.barbIn hb)),
    fun x hb ↦ hB₁B.barbOut (hOut x (hAA₁.barbOut hb)), fun A' hA' ↦ ?_⟩
  obtain ⟨A₁', hA₁', hsim1⟩ := hAA₁.tau hA'
  obtain ⟨B₁', P₂, Q₂, hB₁', hsim2, hR2, hsim3⟩ := hTau A₁' hA₁'
  obtain ⟨B', hB', hsim4⟩ := hB₁B.tau hB₁'
  exact ⟨B', hB', P₂, Q₂, hsim1.trans hsim2, hR2, hsim3.trans hsim4⟩

/-- Coincidence of strong barbed similarity up to `\dot{\lesssim}` with `\dot{\lesssim}`. -/
theorem barbSimUpTo_iff_barbSim (P Q : Proc) : BarbSimUpTo P Q ↔ BarbSim P Q := by
  constructor
  · rintro ⟨R, hR, hRPQ⟩
    exact BarbSim.of_upTo hR hRPQ
  · intro h
    refine ⟨BarbSim, ?_, h⟩
    intro A B hAB
    refine ⟨fun x hb ↦ hAB.barbIn hb, fun x hb ↦ hAB.barbOut hb, fun A' hA' ↦ ?_⟩
    obtain ⟨B', hB', hAB'⟩ := hAB.tau hA'
    exact ⟨B', A', B', hB', BarbSim.refl A', hAB', BarbSim.refl B'⟩

/-! ### Non-Contextual Closure of Strong Barbed Similarity -/

/-- Strong barbed similarity is not contextually closed:
`\bar{0}1.\bar{2}3.\mathbf{0} \dot{\lesssim} \bar{0}1.\mathbf{0}`, yet under the parallel
context `[\_] | 0(4).\mathbf{0}` strong barbed similarity fails. -/
theorem barbSim_not_contextual :
    ∃ (P Q : Proc) (C : ProcCtx),
      BarbSim P Q ∧ ¬ BarbSim (C.fill P) (C.fill Q) := by
  let P : Proc := .out 0 1 (.out 2 3 .zero)
  let Q : Proc := .out 0 1 .zero
  let C : ProcCtx := .parL .hole (.inp 0 4 .zero)
  refine ⟨P, Q, C, ?_, ?_⟩
  · refine BarbSim.coind (R := fun A B ↦ A = P ∧ B = Q) ?_ ⟨rfl, rfl⟩
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨fun u hb ↦ False.elim (barbIn_out_iff 0 1 u _ hb),
      fun u hb ↦ (barbOut_out_iff 0 1 u _).mpr ((barbOut_out_iff 0 1 u _).mp hb),
      fun _ hstep ↦ by cases hstep.inv_out.1⟩
  · intro hsim
    have hstepP :
        Step (C.fill P) .tau (.par (.out 2 3 .zero) (Proc.zero.subst (Subst.single 4 1))) :=
      Step.comL (Step.out 0 1 (.out 2 3 .zero)) (Step.inp 0 4 .zero (by decide))
    obtain ⟨Q', hstepQ, hsim'⟩ := hsim.tau hstepP
    have hbarbP' : BarbOut (.par (.out 2 3 .zero) (Proc.zero.subst (Subst.single 4 1))) 2 :=
      (barbOut_par_iff _ _ 2).mpr (Or.inl ((barbOut_out_iff 2 3 2 .zero).mpr rfl))
    have hbarbQ' : BarbOut Q' 2 := hsim'.barbOut hbarbP'
    simp only [C, Q, ProcCtx.fill_parL, ProcCtx.fill_hole] at hstepQ
    rcases hstepQ.inv_par with
      ⟨_, h1, _, _⟩ | ⟨_, h2, _, _⟩ |
      ⟨a, b, z, P₁, Q₁, _, h1, h2, rfl⟩ | ⟨_, _, _, _, _, _, h1, _, _⟩ |
      ⟨_, _, _, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, h1, _, _⟩
    · cases h1.inv_out.1
    · rcases h2.inv_inp with ⟨_, hEq, _, _, _⟩; cases hEq
    · rcases h1.inv_out with ⟨hEq1, rfl⟩
      rcases h2.inv_inp with ⟨_, _, _, _, rfl⟩
      simp only [Proc.swap_zero, Proc.subst_zero, barbOut_par_iff] at hbarbQ'
      rcases hbarbQ' with (⟨_, _, hz⟩ | ⟨_, _, hz⟩) | (⟨_, _, hz⟩ | ⟨_, _, hz⟩) <;>
        exact hz.inv_zero
    · rcases h1.inv_out with ⟨hEq, _⟩; cases hEq
    · rcases h1.inv_out with ⟨hEq, _⟩; cases hEq
    · rcases h1.inv_out with ⟨hEq, _⟩; cases hEq

/-! ### Strong Barbed Precongruence and Lemma 3.4 (`lem:larg_precong`) -/

/-- *Strong barbed precongruence* `P \lesssim Q`:
for every context `C`, `C[P] \dot{\lesssim} C[Q]`. -/
@[expose] def BarbPrecong (P Q : Proc) : Prop :=
  ∀ C_P C_Q, PCtx P C_P Q C_Q → BarbSim C_P C_Q

lemma barbPrecong_def (P Q : Proc) :
    BarbPrecong P Q = ∀ C_P C_Q, PCtx P C_P Q C_Q → BarbSim C_P C_Q := rfl

lemma barbPrecong_iff_forall_ctx (P Q : Proc) :
    BarbPrecong P Q ↔ ∀ C : ProcCtx, BarbSim (C.fill P) (C.fill Q) := by
  constructor
  · intro h C
    exact h (C.fill P) (C.fill Q) ⟨C, rfl, rfl⟩
  · intro h C_P C_Q hC
    rcases hC with ⟨C, rfl, rfl⟩
    exact h C

/-- Union of all precongruences included in strong barbed similarity. -/
@[expose] def LargestPrecongInBarbSim (P Q : Proc) : Prop :=
  ∃ R : Proc → Proc → Prop, IsPrecongruence R ∧ (∀ A B, R A B → BarbSim A B) ∧ R P Q

lemma largestPrecongInBarbSim_def (P Q : Proc) :
    LargestPrecongInBarbSim P Q =
      ∃ R : Proc → Proc → Prop, IsPrecongruence R ∧ (∀ A B, R A B → BarbSim A B) ∧ R P Q := rfl

namespace BarbPrecong

/-- Reflexivity of strong barbed precongruence. -/
theorem refl (P : Proc) : BarbPrecong P P := by
  intro C_P C_Q hC
  rw [hC.func]
  exact BarbSim.refl C_Q

/-- Transitivity of strong barbed precongruence. -/
theorem trans {P Q S : Proc} (h₁ : BarbPrecong P Q) (h₂ : BarbPrecong Q S) :
    BarbPrecong P S := by
  intro C_P C_S hC
  obtain ⟨C_Q, hPQ, hQS⟩ := hC.trans Q
  exact (h₁ C_P C_Q hPQ).trans (h₂ C_Q C_S hQS)

/-- Strong barbed precongruence is included in strong barbed similarity. -/
theorem to_barbSim {P Q : Proc} (h : BarbPrecong P Q) : BarbSim P Q :=
  h P Q (PCtx.hole P Q)

/-- Strong barbed precongruence is a precongruence. -/
theorem isPrecongruence : IsPrecongruence BarbPrecong := by
  refine ⟨refl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂, ?_⟩
  intro P Q C_P C_Q hPQ hC C_CP C_CQ hC'
  exact hPQ C_CP C_CQ (hC.comp hC')

/-- Maximality: every precongruence included in strong barbed similarity is included in
`BarbPrecong`. -/
theorem largest {R : Proc → Proc → Prop} (hpre : IsPrecongruence R)
    (hsub : ∀ A B, R A B → BarbSim A B) {P Q : Proc} (h : R P Q) : BarbPrecong P Q := by
  intro C_P C_Q hC
  exact hsub C_P C_Q (hpre.2.2 P Q C_P C_Q h hC)

/-- Structural congruence is included in strong barbed precongruence. -/
theorem of_structCong {P Q : Proc} (h : StructCong P Q) : BarbPrecong P Q :=
  largest StructCong.isPrecongruence (fun _ _ hc ↦ BarbSim.of_structCong hc) h

end BarbPrecong

/-- Strong barbed precongruence coincides with the largest precongruence included in strong
barbed similarity. -/
theorem barbPrecong_iff_largestPrecong (P Q : Proc) :
    BarbPrecong P Q ↔ LargestPrecongInBarbSim P Q := by
  constructor
  · intro h
    exact ⟨BarbPrecong, BarbPrecong.isPrecongruence, fun _ _ h' ↦ h'.to_barbSim, h⟩
  · rintro ⟨R, hpre, hsub, hRPQ⟩
    exact BarbPrecong.largest hpre hsub hRPQ

end Papers.arxiv_2607_12652.PiCalculus
