module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13889.PoleOrder

/-!
# Commensurable Scale Synchronization and Common Gamma Factor Multisets

Establishes the commensurability partitioning and pole-lattice separation step of the
Kaczorowski–Perelli (2000) transformation algorithm: given two reduced admissible
`RationalGammaFactor`s $u_1, u_2$ whose underlying Gamma factors have equal pole multiplicity
`poleCount` outside a finite exceptional set $Z \subset \mathbb{C}$, repeated forward applications
of the Legendre–Gauss multiplication formula (`MultReachable`) synchronize commensurable
$\lambda$-classes onto a common scale and produce admissible reduced descendants $u_1', u_2'$ with
identical Gamma parameter multisets `u₁'.gamma.factors = u₂'.gamma.factors`.

## Main declarations

- `scaleLead`, `formulaReachable_scaleLead`: scaling `leadCoeff` commutes with `FormulaReachable`.
- `MultReachable`, `MultReachable.exists_const_inv_eval`: forward multiplication chains preserve
  `leadCoeff`, `zeros`, and `poles` while scaling `(gamma.eval s)⁻¹` by a nonzero constant $M$ and
  updating $\omega \mapsto \omega \overline{M} / M$.
- `MultSymmStep`, `MultSymmReachable`: symmetric multiplication-only reachability (without factorial
  moves) used for reduced Gamma factors.
- `exists_common_factors_of_poleCount_eq`: transforms two reduced admissible Gamma factors with
  cofinitely equal `poleCount` to identical parameter multisets via forward `MultReachable` chains.
- `exists_common_factors_of_commensurable`: transforms two commensurable ($h_F = 1$) admissible
  Gamma factors with everywhere equal `poleCount` to identical parameter multisets via forward
  `MultReachable` chains.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 1 & Section 3 (citing Kaczorowski–Perelli 2000, Theorem 1: synchronization of
    commensurable $\lambda_j$-classes via the Legendre–Gauss multiplication formula):
    `MultReachable`, `MultSymmReachable`, `exists_common_factors_of_poleCount_eq`,
    `exists_common_factors_of_commensurable`.

## Formalization Notes

None.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Leading-Coefficient Scaling and Multiplication-Only Reachability -/

/-- Multiply the leading rational constant `rg.leadCoeff` by $c \in \mathbb{C}$, leaving `zeros`,
`poles`, and `gamma` unchanged. -/
def scaleLead (c : ℂ) (rg : RationalGammaFactor) : RationalGammaFactor where
  leadCoeff := c * rg.leadCoeff
  zeros := rg.zeros
  poles := rg.poles
  gamma := rg.gamma

@[simp, grind =]
theorem scaleLead_leadCoeff (c : ℂ) (rg : RationalGammaFactor) :
    (scaleLead c rg).leadCoeff = c * rg.leadCoeff := by rfl

@[simp, grind =]
theorem scaleLead_zeros (c : ℂ) (rg : RationalGammaFactor) :
    (scaleLead c rg).zeros = rg.zeros := by rfl

@[simp, grind =]
theorem scaleLead_poles (c : ℂ) (rg : RationalGammaFactor) :
    (scaleLead c rg).poles = rg.poles := by rfl

@[simp, grind =]
theorem scaleLead_gamma (c : ℂ) (rg : RationalGammaFactor) :
    (scaleLead c rg).gamma = rg.gamma := by rfl

/-- Elementary formula steps commute with `scaleLead c`. -/
theorem formulaStep_scaleLead (c : ℂ) {rg rg' : RationalGammaFactor}
    (h : FormulaStep rg rg') : FormulaStep (scaleLead c rg) (scaleLead c rg') := by
  rw [formulaStep_def] at h ⊢
  rcases h with h | h | h | h | h | h
  · rw [multStep_def] at h
    obtain ⟨lam, mu, M, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact Or.inl ((multStep_def _ _).mpr ⟨lam, mu, M, m, h1, h2, h3, h4,
      by simp [h5], h6, h7, h8, h9, h10⟩)
  · rw [multStep_def] at h
    obtain ⟨lam, mu, M, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact Or.inr (Or.inl ((multStep_def _ _).mpr ⟨lam, mu, M, m, h1, h2, h3, h4,
      by simp [h5], h6, h7, h8, h9, h10⟩))
  · rw [factExpandStep_def] at h
    obtain ⟨lam, mu, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact Or.inr (Or.inr (Or.inl ((factExpandStep_def _ _).mpr ⟨lam, mu, M, h1, h2, h3,
      by simp [h4]; ring, h5, h6, h7, h8, h9⟩)))
  · rw [factExpandStep_def] at h
    obtain ⟨lam, mu, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ((factExpandStep_def _ _).mpr ⟨lam, mu, M, h1, h2, h3,
      by simp [h4]; ring, h5, h6, h7, h8, h9⟩))))
  · rw [factContractStep_def] at h
    obtain ⟨lam, mu, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((factContractStep_def _ _).mpr
      ⟨lam, mu, M, h1, h2, h3, by simp [h4]; ring, h5, h6, h7, h8, h9⟩)))))
  · rw [factContractStep_def] at h
    obtain ⟨lam, mu, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((factContractStep_def _ _).mpr
      ⟨lam, mu, M, h1, h2, h3, by simp [h4]; ring, h5, h6, h7, h8, h9⟩)))))

/-- Reachability chains commute with `scaleLead c`. -/
theorem formulaReachable_scaleLead (c : ℂ) {rg rg' : RationalGammaFactor}
    (h : FormulaReachable rg rg') :
    FormulaReachable (scaleLead c rg) (scaleLead c rg') := by
  rw [formulaReachable_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (formulaStep_scaleLead c hstep)

/-- Forward reachability using only applications of the Legendre–Gauss multiplication formula. -/
def MultReachable : RationalGammaFactor → RationalGammaFactor → Prop :=
  Relation.ReflTransGen MultStep

theorem multReachable_def (rg rg' : RationalGammaFactor) :
    MultReachable rg rg' ↔ Relation.ReflTransGen MultStep rg rg' := by rfl

/-- Reflexivity of `MultReachable`. -/
theorem MultReachable.refl (rg : RationalGammaFactor) : MultReachable rg rg :=
  (multReachable_def rg rg).mpr Relation.ReflTransGen.refl

/-- Prepend a single `MultStep` to a `MultReachable` chain. -/
theorem MultStep.head_multReachable {a b c : RationalGammaFactor}
    (hab : MultStep a b) (hbc : MultReachable b c) : MultReachable a c :=
  (multReachable_def a c).mpr (Relation.ReflTransGen.head hab ((multReachable_def b c).mp hbc))

/-- Transitivity of `MultReachable`. -/
theorem MultReachable.trans {a b c : RationalGammaFactor}
    (hab : MultReachable a b) (hbc : MultReachable b c) : MultReachable a c :=
  (multReachable_def a c).mpr
    (Relation.ReflTransGen.trans ((multReachable_def a b).mp hab) ((multReachable_def b c).mp hbc))

/-- Every `MultReachable` chain is a `FormulaReachable` chain. -/
theorem MultReachable.formulaReachable {rg rg' : RationalGammaFactor}
    (h : MultReachable rg rg') : FormulaReachable rg rg' := by
  rw [multReachable_def] at h
  rw [formulaReachable_def]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ((formulaStep_def _ _).mpr (Or.inl hstep))

/-- Admissibility preservation along `MultReachable`. -/
theorem MultReachable.isAdmissible {rg rg' : RationalGammaFactor}
    (h : MultReachable rg rg') (hadm : rg.IsAdmissible) : rg'.IsAdmissible :=
  FormulaReachable.isAdmissible h.formulaReachable hadm

/-- Symmetric single-step relation using only the Legendre–Gauss multiplication formula or its
inverse (zero applications of the factorial formula). -/
def MultSymmStep (rg rg' : RationalGammaFactor) : Prop :=
  MultStep rg rg' ∨ MultStep rg' rg

theorem multSymmStep_def (rg rg' : RationalGammaFactor) :
    MultSymmStep rg rg' ↔ MultStep rg rg' ∨ MultStep rg' rg := by rfl

/-- Reachability using only the Legendre–Gauss multiplication formula and its inverse, without
any application of the Euler factorial formula. -/
def MultSymmReachable : RationalGammaFactor → RationalGammaFactor → Prop :=
  Relation.ReflTransGen MultSymmStep

theorem multSymmReachable_def (rg rg' : RationalGammaFactor) :
    MultSymmReachable rg rg' ↔ Relation.ReflTransGen MultSymmStep rg rg' := by rfl

/-- Every forward `MultReachable` chain is a `MultSymmReachable` chain. -/
theorem MultReachable.multSymmReachable {rg rg' : RationalGammaFactor}
    (h : MultReachable rg rg') : MultSymmReachable rg rg' := by
  rw [multReachable_def] at h
  rw [multSymmReachable_def]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ((multSymmStep_def _ _).mpr (Or.inl hstep))

/-- Symmetry of `MultSymmReachable`. -/
theorem MultSymmReachable.symm {rg₁ rg₂ : RationalGammaFactor}
    (h : MultSymmReachable rg₁ rg₂) : MultSymmReachable rg₂ rg₁ := by
  rw [multSymmReachable_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rw [multSymmStep_def] at hstep
    exact Relation.ReflTransGen.head ((multSymmStep_def _ _).mpr hstep.symm) ih

/-- Transitivity of `MultSymmReachable`. -/
theorem MultSymmReachable.trans {a b c : RationalGammaFactor}
    (hab : MultSymmReachable a b) (hbc : MultSymmReachable b c) : MultSymmReachable a c :=
  (multSymmReachable_def a c).mpr
    (Relation.ReflTransGen.trans ((multSymmReachable_def a b).mp hab)
      ((multSymmReachable_def b c).mp hbc))

/-- Every `MultSymmReachable` chain is a `FormulaReachable` chain. -/
theorem MultSymmReachable.formulaReachable {rg rg' : RationalGammaFactor}
    (h : MultSymmReachable rg rg') : FormulaReachable rg rg' := by
  rw [multSymmReachable_def] at h
  rw [formulaReachable_def]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rw [multSymmStep_def] at hstep
    rcases hstep with hs | hs
    · exact Relation.ReflTransGen.tail ih ((formulaStep_def _ _).mpr (Or.inl hs))
    · exact Relation.ReflTransGen.tail ih ((formulaStep_def _ _).mpr (Or.inr (Or.inl hs)))

/-- Along any forward `MultReachable` chain from an admissible `rg`, the rational factor data
(`leadCoeff`, `zeros`, `poles`) is completely unchanged, `(rg'.gamma.eval s)⁻¹ =
M * (rg.gamma.eval s)⁻¹` for a nonzero scalar $M$, and $\omega' = \omega \overline{M} / M$. -/
theorem MultReachable.exists_const_inv_eval {rg rg' : RationalGammaFactor}
    (hadm : rg.IsAdmissible) (h : MultReachable rg rg') :
    rg'.leadCoeff = rg.leadCoeff ∧
    rg'.zeros = rg.zeros ∧
    rg'.poles = rg.poles ∧
    ∃ M : ℂ, M ≠ 0 ∧
      (∀ s : ℂ, (rg'.gamma.eval s)⁻¹ = M * (rg.gamma.eval s)⁻¹) ∧
      rg'.gamma.omega = rg.gamma.omega * starRingEnd ℂ M / M := by
  rw [multReachable_def] at h
  induction h with
  | refl =>
    exact ⟨rfl, rfl, rfl, 1, one_ne_zero, fun _ ↦ by simp, by simp⟩
  | @tail b c h_ab h_bc ih =>
    have hadm_b : b.IsAdmissible :=
      MultReachable.isAdmissible ((multReachable_def _ _).mpr h_ab) hadm
    obtain ⟨hl_b, hz_b, hp_b, M₁, hM₁, heval₁, hω₁⟩ := ih
    obtain ⟨M₂, hM₂, heval₂, hω₂⟩ := inv_gamma_eval_of_multStep hadm_b h_bc
    rw [multStep_def] at h_bc
    obtain ⟨_, _, _, _, _, _, _, _, hl_c, hz_c, hp_c, _, _, _⟩ := h_bc
    refine ⟨hl_c.trans hl_b, hz_c.trans hz_b, hp_c.trans hp_b,
      M₂ * M₁, mul_ne_zero hM₂ hM₁, fun s ↦ ?_, ?_⟩
    · rw [heval₂ s, heval₁ s, mul_assoc]
    · rw [hω₂, hω₁, map_mul]
      field_simp [hM₁, hM₂]

private def addFactors (A : Multiset (ℝ × ℂ)) (rg : RationalGammaFactor) : RationalGammaFactor where
  leadCoeff := rg.leadCoeff
  zeros := rg.zeros
  poles := rg.poles
  gamma := { omega := rg.gamma.omega
             conductor := rg.gamma.conductor
             factors := rg.gamma.factors + A }

private lemma multStep_addFactors (A : Multiset (ℝ × ℂ)) {rg rg' : RationalGammaFactor}
    (h : MultStep rg rg') : MultStep (addFactors A rg) (addFactors A rg') := by
  rw [multStep_def] at h ⊢
  obtain ⟨lam, mu, M, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨lam, mu, M + A, m, h1, h2, h3,
    by dsimp [addFactors]; rw [h4, Multiset.cons_add], h5, h6, h7, h8, h9, ?_⟩
  dsimp [addFactors]
  rw [h10, add_assoc]
  rfl

private lemma multReachable_addFactors (A : Multiset (ℝ × ℂ)) {rg rg' : RationalGammaFactor}
    (h : MultReachable rg rg') : MultReachable (addFactors A rg) (addFactors A rg') := by
  rw [multReachable_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (multStep_addFactors A hstep)

/-! ### 2. Pole-Order Preservation and Commensurable Scale Synchronization -/

private lemma poleCount_eq_of_multStep {rg rg' : RationalGammaFactor}
    (hadm : rg.IsAdmissible) (h : MultStep rg rg') (z : ℂ) :
    poleCount rg.gamma z = poleCount rg'.gamma z := by
  have hadm' : rg'.IsAdmissible := h.isAdmissible hadm
  obtain ⟨M, hM, hratio, _⟩ := inv_gamma_eval_of_multStep hadm h
  exact (poleCount_eq_of_eventually_ratio_ne_zero hadm'.gamma_isAdmissible
    hadm.gamma_isAdmissible continuousAt_const hM (Eventually.of_forall hratio)).symm

private lemma multStep_isReduced {rg rg' : RationalGammaFactor} (hadm : rg.IsAdmissible)
    (h : MultStep rg rg') (hred : rg.gamma.IsReduced) : rg'.gamma.IsReduced := by
  have hadm' := h.isAdmissible hadm
  rw [multStep_def] at h
  obtain ⟨lam, mu, M, m, _, _, hm, hf, _, _, _, _, _, hf'⟩ := h
  refine (GammaFactor.isReduced_def _).mpr ⟨hadm'.gamma_isAdmissible, fun p hp ↦ ?_⟩
  rw [hf', Multiset.mem_add] at hp
  rcases hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hp
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmu_lt : mu.re < 1 :=
      hred.shift_re_lt_one (by rw [hf]; exact Multiset.mem_cons_self _ _)
    change ((mu + (k : ℂ)) / (m : ℂ)).re < 1
    rw [← Complex.ofReal_natCast m, div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, inv_mul_lt_iff₀ hm_pos, mul_one]
    have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  · exact hred.shift_re_lt_one (by rw [hf]; exact Multiset.mem_cons_of_mem hp)

private lemma multReachable_isReduced {rg rg' : RationalGammaFactor} (hadm : rg.IsAdmissible)
    (hred : rg.gamma.IsReduced) (h : MultReachable rg rg') : rg'.gamma.IsReduced := by
  rw [multReachable_def] at h
  induction h with
  | refl => exact hred
  | @tail b c h_ab h_bc ih =>
    exact multStep_isReduced (MultReachable.isAdmissible ((multReachable_def _ _).mpr h_ab) hadm)
      h_bc ih

private lemma batch_multStep_commensurable (lam₀ : ℝ) :
    ∀ (A B : Multiset (ℝ × ℂ)) (u : RationalGammaFactor),
      u.IsAdmissible → u.gamma.factors = A + B →
      (∀ p ∈ A, ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) * lam₀ = p.1) →
      ∃ (A' : Multiset (ℝ × ℂ)) (u' : RationalGammaFactor),
        MultReachable u u' ∧ u'.IsAdmissible ∧
        (∀ z : ℂ, poleCount u.gamma z = poleCount u'.gamma z) ∧
        u'.gamma.factors = A' + B ∧ (∀ q ∈ A', q.1 = lam₀) := by
  intro A
  induction A using Multiset.induction_on with
  | empty =>
    intro B u hadm hf _
    exact ⟨0, u, MultReachable.refl u, hadm, fun _ ↦ rfl, by simpa using hf, by simp⟩
  | @cons p A₀ ih =>
    intro B u hadm hf hcomm
    obtain ⟨m, hm, hmul⟩ := hcomm p (Multiset.mem_cons_self _ _)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    let S_p : Multiset (ℝ × ℂ) :=
      (Finset.range m).val.map fun k : ℕ ↦ (p.1 / m, (p.2 + k) / m)
    let u₁ : RationalGammaFactor :=
      { leadCoeff := u.leadCoeff
        zeros := u.zeros
        poles := u.poles
        gamma := { omega := u.gamma.omega * starRingEnd ℂ (multFormulaConst m p.2) /
                            multFormulaConst m p.2
                   conductor := u.gamma.conductor * (m : ℝ) ^ p.1
                   factors := S_p + (A₀ + B) } }
    have hpmem : p ∈ u.gamma.factors := by
      rw [hf]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
    have hstep : MultStep u u₁ :=
      (multStep_def u u₁).mpr
        ⟨p.1, p.2, A₀ + B, m, hadm.gamma_isAdmissible.scale_pos hpmem,
         hadm.gamma_isAdmissible.shift_re_nonneg hpmem, hm,
         by rw [hf, Multiset.cons_add], rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hadm₁ : u₁.IsAdmissible := hstep.isAdmissible hadm
    have hf₁ : u₁.gamma.factors = A₀ + (S_p + B) := by
      dsimp [u₁]
      rw [← add_assoc, add_comm S_p A₀, add_assoc]
    obtain ⟨A₀', u', hreach', hadm', hpc', hf', hA₀'⟩ :=
      ih (S_p + B) u₁ hadm₁ hf₁ fun q hq ↦ hcomm q (Multiset.mem_cons_of_mem hq)
    refine ⟨A₀' + S_p, u', hstep.head_multReachable hreach', hadm',
      fun z ↦ (poleCount_eq_of_multStep hadm hstep z).trans (hpc' z), ?_, ?_⟩
    · rw [hf', add_assoc]
    · intro q hq
      rw [Multiset.mem_add] at hq
      rcases hq with hq | hq
      · exact hA₀' q hq
      · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hq
        dsimp
        rw [← hmul, mul_div_cancel_left₀ _ hm_ne]

private lemma exists_nat_not_pole_of_incommensurable {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (mu₀ : ℂ)
    {q : ℝ × ℂ} (hq_pos : 0 < q.1)
    (hinc : ¬ ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * q.1 = (a : ℝ) * lam₀) :
    ∃ N_q : ℕ, ∀ n ≥ N_q,
      ¬ ∃ k : ℕ, (q.1 : ℂ) * ((-(n : ℂ) - mu₀) / (lam₀ : ℂ)) + q.2 = -(k : ℂ) := by
  let z : ℕ → ℂ := fun n ↦ (-(n : ℂ) - mu₀) / (lam₀ : ℂ)
  by_cases hex : ∃ n : ℕ, ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ)
  · obtain ⟨n₁, k₁, hk₁⟩ := hex
    refine ⟨n₁ + 1, fun n₂ hn₂ ⟨k₂, hk₂⟩ ↦ ?_⟩
    apply hinc
    have hsub : (q.1 : ℂ) * (z n₁ - z n₂) = ((k₂ : ℂ) - (k₁ : ℂ)) := by
      linear_combination hk₁ - hk₂
    have hzdiff : z n₁ - z n₂ = ((n₂ : ℂ) - (n₁ : ℂ)) / (lam₀ : ℂ) := by dsimp [z]; ring
    rw [hzdiff] at hsub
    have hre := congr_arg Complex.re hsub
    have hre_lhs : ((q.1 : ℂ) * (((n₂ : ℂ) - (n₁ : ℂ)) / (lam₀ : ℂ))).re =
        q.1 * ((n₂ : ℝ) - (n₁ : ℝ)) / lam₀ := by
      rw [← Complex.ofReal_natCast n₂, ← Complex.ofReal_natCast n₁, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_assoc]
    rw [hre_lhs] at hre
    simp only [Complex.sub_re, Complex.natCast_re] at hre
    have hn_lt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hn₂)
    have hpos_lhs : 0 < q.1 * ((n₂ : ℝ) - (n₁ : ℝ)) / lam₀ :=
      div_pos (mul_pos hq_pos (sub_pos.mpr hn_lt)) hlam₀
    have hk_real : (k₁ : ℝ) < (k₂ : ℝ) := by linarith
    have hk_lt : k₁ < k₂ := Nat.cast_lt.mp hk_real
    refine ⟨k₂ - k₁, n₂ - n₁, Nat.sub_ne_zero_of_lt hk_lt,
      Nat.sub_ne_zero_of_lt (Nat.lt_of_succ_le hn₂), ?_⟩
    rw [Nat.cast_sub (Nat.lt_of_succ_le hn₂).le, Nat.cast_sub hk_lt.le]
    rw [div_eq_iff hlam₀.ne'] at hre
    linarith
  · exact ⟨0, fun n _ h ↦ hex ⟨n, h⟩⟩

private lemma equal_scale_submultiset_eq {h₁ h₂ : GammaFactor}
    (hred₁ : h₁.IsReduced) (hred₂ : h₂.IsReduced)
    {A₁ B₁ A₂ B₂ : Multiset (ℝ × ℂ)} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hf₁ : h₁.factors = A₁ + B₁) (hf₂ : h₂.factors = A₂ + B₂)
    (hA₁ : ∀ p ∈ A₁, p.1 = lam₀) (hA₂ : ∀ p ∈ A₂, p.1 = lam₀)
    (hB : ∀ q ∈ B₁ + B₂, ¬ ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * q.1 = (a : ℝ) * lam₀)
    {Z : Finset ℂ} (hpc : ∀ z ∉ Z, poleCount h₁ z = poleCount h₂ z) :
    A₁ = A₂ := by
  classical
  ext p
  by_cases hp1 : p.1 = lam₀
  · by_cases hmem : p ∈ A₁ + A₂
    · have hmu_re : 0 ≤ p.2.re ∧ p.2.re < 1 := by
        rw [Multiset.mem_add] at hmem
        rcases hmem with h1 | h2
        · have hm1 : p ∈ h₁.factors := by rw [hf₁]; exact Multiset.mem_add.mpr (Or.inl h1)
          exact ⟨hred₁.isAdmissible.shift_re_nonneg hm1, hred₁.shift_re_lt_one hm1⟩
        · have hm2 : p ∈ h₂.factors := by rw [hf₂]; exact Multiset.mem_add.mpr (Or.inl h2)
          exact ⟨hred₂.isAdmissible.shift_re_nonneg hm2, hred₂.shift_re_lt_one hm2⟩
      let z : ℕ → ℂ := fun n ↦ (-(n : ℂ) - p.2) / (lam₀ : ℂ)
      have hlam₀_ne : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₀.ne'
      have hz_inj : Function.Injective z := by
        intro n₁ n₂ heq
        dsimp [z] at heq
        have h1 := (div_left_inj₀ hlam₀_ne).mp heq
        have h2 : (n₁ : ℂ) = (n₂ : ℂ) := by linear_combination -h1
        exact Nat.cast_injective h2
      have hZ_fin : {n : ℕ | z n ∈ Z}.Finite := Z.finite_toSet.preimage hz_inj.injOn
      obtain ⟨N_Z, hN_Z⟩ := hZ_fin.bddAbove
      have hB_bound : ∀ q ∈ B₁ + B₂, ∃ N_q : ℕ, ∀ n ≥ N_q,
          ¬ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ) := by
        intro q hq
        have hq_pos : 0 < q.1 := by
          rw [Multiset.mem_add] at hq
          rcases hq with hq1 | hq2
          · exact hred₁.isAdmissible.scale_pos
              (by rw [hf₁]; exact Multiset.mem_add.mpr (Or.inr hq1))
          · exact hred₂.isAdmissible.scale_pos
              (by rw [hf₂]; exact Multiset.mem_add.mpr (Or.inr hq2))
        exact exists_nat_not_pole_of_incommensurable hlam₀ p.2 hq_pos (hB q hq)
      let S_B : Finset (ℝ × ℂ) := (B₁ + B₂).toFinset
      have hB_all : ∃ N_B : ℕ, ∀ n ≥ N_B, ∀ q ∈ B₁ + B₂,
          ¬ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ) := by
        have hfun : ∀ q : ℝ × ℂ, ∃ N_q : ℕ, q ∈ S_B → ∀ n ≥ N_q,
            ¬ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ) := by
          intro q
          by_cases hq : q ∈ S_B
          · obtain ⟨N_q, hNq⟩ := hB_bound q (Multiset.mem_toFinset.mp hq)
            exact ⟨N_q, fun _ ↦ hNq⟩
          · exact ⟨0, fun h ↦ absurd h hq⟩
        choose N_fun hN_fun using hfun
        refine ⟨S_B.sup N_fun, fun n hn q hq ↦ ?_⟩
        have hqS : q ∈ S_B := Multiset.mem_toFinset.mpr hq
        exact hN_fun q hqS n (le_trans (Finset.le_sup hqS) hn)
      obtain ⟨N_B, hN_B⟩ := hB_all
      let n := max N_Z N_B + 1
      have hzn_Z : z n ∉ Z := fun hmZ ↦ by
        have hle := hN_Z hmZ
        have : N_Z < n := Nat.lt_succ_of_le (le_max_left _ _)
        omega
      have hcount_A : ∀ (A : Multiset (ℝ × ℂ)), (∀ q ∈ A, q.1 = lam₀) →
          (∀ q ∈ A, 0 ≤ q.2.re ∧ q.2.re < 1) →
          (A.filter fun q : ℝ × ℂ ↦ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ)).card =
            A.count p := by
        intro A hA_lam hA_re
        rw [Multiset.count_eq_card_filter_eq]
        congr 1
        refine Multiset.filter_congr fun q hq ↦ ?_
        have hq1 : q.1 = lam₀ := hA_lam q hq
        have hqre := hA_re q hq
        constructor
        · rintro ⟨k, hk⟩
          rw [hq1] at hk
          have hdiff : q.2 - p.2 = (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
            dsimp [z] at hk
            field_simp [hlam₀_ne] at hk
            push_cast
            linear_combination hk
          have hre_d := congr_arg Complex.re hdiff
          simp only [Complex.sub_re, Int.cast_sub, Int.cast_natCast, Complex.natCast_re] at hre_d
          have hint0 : (n : ℤ) - (k : ℤ) = 0 := by
            have hq0 := hqre.1; have hq1' := hqre.2
            have hp0 := hmu_re.1; have hp1' := hmu_re.2
            have hlt1 : (n : ℝ) - (k : ℝ) < 1 := by linarith
            have hgt1 : (-1 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith
            have hlt_z : (n : ℤ) - (k : ℤ) < 1 := by exact_mod_cast hlt1
            have hgt_z : (-1 : ℤ) < (n : ℤ) - (k : ℤ) := by exact_mod_cast hgt1
            omega
          rw [hint0, Int.cast_zero, sub_eq_zero] at hdiff
          exact Prod.ext (hp1.trans hq1.symm) hdiff.symm
        · intro heq
          rw [← heq]
          refine ⟨n, ?_⟩
          dsimp [z]
          rw [hp1]
          field_simp [hlam₀_ne]
          ring
      have hpc1 : poleCount h₁ (z n) = A₁.count p := by
        rw [poleCount_def, hf₁, Multiset.filter_add, Multiset.card_add]
        have hB1 :
            (B₁.filter fun q : ℝ × ℂ ↦ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro q hq
          exact hN_B n (le_trans (le_max_right _ _) (Nat.le_succ _)) q
            (Multiset.mem_add.mpr (Or.inl hq))
        rw [hB1, add_zero]
        refine hcount_A A₁ hA₁ fun q hq ↦ ?_
        have hm1 : q ∈ h₁.factors := by rw [hf₁]; exact Multiset.mem_add.mpr (Or.inl hq)
        exact ⟨hred₁.isAdmissible.shift_re_nonneg hm1, hred₁.shift_re_lt_one hm1⟩
      have hpc2 : poleCount h₂ (z n) = A₂.count p := by
        rw [poleCount_def, hf₂, Multiset.filter_add, Multiset.card_add]
        have hB2 :
            (B₂.filter fun q : ℝ × ℂ ↦ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro q hq
          exact hN_B n (le_trans (le_max_right _ _) (Nat.le_succ _)) q
            (Multiset.mem_add.mpr (Or.inr hq))
        rw [hB2, add_zero]
        refine hcount_A A₂ hA₂ fun q hq ↦ ?_
        have hm2 : q ∈ h₂.factors := by rw [hf₂]; exact Multiset.mem_add.mpr (Or.inl hq)
        exact ⟨hred₂.isAdmissible.shift_re_nonneg hm2, hred₂.shift_re_lt_one hm2⟩
      rw [← hpc1, ← hpc2, hpc (z n) hzn_Z]
    · rw [Multiset.mem_add, not_or] at hmem
      rw [Multiset.count_eq_zero.mpr hmem.1, Multiset.count_eq_zero.mpr hmem.2]
  · have hn1 : p ∉ A₁ := fun h ↦ hp1 (hA₁ p h)
    have hn2 : p ∉ A₂ := fun h ↦ hp1 (hA₂ p h)
    rw [Multiset.count_eq_zero.mpr hn1, Multiset.count_eq_zero.mpr hn2]

private lemma exists_common_divisor_of_commensurable (S : Finset (ℝ × ℂ)) {lam_ref : ℝ}
    (hlam_ref : 0 < lam_ref)
    (hcomm : ∀ p ∈ S, ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * lam_ref) :
    ∃ (B_prod : ℕ) (lam₀ : ℝ), B_prod ≠ 0 ∧ lam₀ = lam_ref / (B_prod : ℝ) ∧ 0 < lam₀ ∧
      ∀ p ∈ S, ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) * lam₀ = p.1 := by
  classical
  have hrat : ∀ p : ℝ × ℂ, ∃ ab : ℕ × ℕ,
      p ∈ S → ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ (ab.2 : ℝ) * p.1 = (ab.1 : ℝ) * lam_ref := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨a, b, ha, hb, hab⟩ := hcomm p hp
      exact ⟨(a, b), fun _ ↦ ⟨ha, hb, hab⟩⟩
    · exact ⟨(1, 1), fun h ↦ absurd h hp⟩
  choose ab hab using hrat
  let B_prod : ℕ := ∏ p ∈ S, (ab p).2
  have hB_prod_ne : B_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hab p hp).2.1
  have hB_prod_pos : (0 : ℝ) < (B_prod : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB_prod_ne)
  let lam₀ : ℝ := lam_ref / (B_prod : ℝ)
  refine ⟨B_prod, lam₀, hB_prod_ne, rfl, div_pos hlam_ref hB_prod_pos, fun p hpS ↦ ?_⟩
  obtain ⟨ha, hb, hab_eq⟩ := hab p hpS
  have hdvd : (ab p).2 ∣ B_prod := Finset.dvd_prod_of_mem _ hpS
  let m := (ab p).1 * (B_prod / (ab p).2)
  have hquot_ne : B_prod / (ab p).2 ≠ 0 := fun h0 ↦
    hB_prod_ne (by rw [← Nat.mul_div_cancel' hdvd, h0, mul_zero])
  refine ⟨m, Nat.mul_ne_zero ha hquot_ne, ?_⟩
  dsimp [m, lam₀]
  rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hb)]
  have hb_real : ((ab p).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hB_real : (B_prod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_prod_ne
  calc (((ab p).1 : ℝ) * ((B_prod : ℝ) / ((ab p).2 : ℝ))) * (lam_ref / (B_prod : ℝ))
      = (((ab p).1 : ℝ) * lam_ref) / ((ab p).2 : ℝ) := by field_simp [hb_real, hB_real]
    _ = p.1 := by rw [← hab_eq, mul_div_cancel_left₀ _ hb_real]

/-- Given two reduced admissible `RationalGammaFactor`s $u_1, u_2$ whose underlying Gamma factors
have equal pole multiplicity `poleCount` outside a finite set $Z \subset \mathbb{C}$, forward
applications of the Legendre–Gauss multiplication formula (`MultReachable`) transform them into
admissible `RationalGammaFactor`s $u_1', u_2'$ with identical Gamma parameter multisets
`u₁'.gamma.factors = u₂'.gamma.factors`. -/
theorem exists_common_factors_of_poleCount_eq (Z : Finset ℂ) {u₁ u₂ : RationalGammaFactor}
    (hadm₁ : u₁.IsAdmissible) (hred₁ : u₁.gamma.IsReduced)
    (hadm₂ : u₂.IsAdmissible) (hred₂ : u₂.gamma.IsReduced)
    (hpc : ∀ z ∉ Z, poleCount u₁.gamma z = poleCount u₂.gamma z) :
    ∃ u₁' u₂' : RationalGammaFactor,
      MultReachable u₁ u₁' ∧ MultReachable u₂ u₂' ∧
      u₁'.IsAdmissible ∧ u₂'.IsAdmissible ∧
      u₁'.gamma.factors = u₂'.gamma.factors := by
  classical
  have hgen :
      ∀ (N : ℕ) (x₁ x₂ : RationalGammaFactor),
        x₁.gamma.factors.card + x₂.gamma.factors.card = N →
        x₁.IsAdmissible → x₁.gamma.IsReduced →
        x₂.IsAdmissible → x₂.gamma.IsReduced →
        (∀ z ∉ Z, poleCount x₁.gamma z = poleCount x₂.gamma z) →
        ∃ x₁' x₂' : RationalGammaFactor,
          MultReachable x₁ x₁' ∧ MultReachable x₂ x₂' ∧
          x₁'.IsAdmissible ∧ x₂'.IsAdmissible ∧
          x₁'.gamma.factors = x₂'.gamma.factors := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro x₁ x₂ hcard hx_adm₁ hx_red₁ hx_adm₂ hx_red₂ hx_pc
      by_cases hempty : x₁.gamma.factors + x₂.gamma.factors = 0
      · rw [← Multiset.card_eq_zero, Multiset.card_add, Nat.add_eq_zero_iff,
          Multiset.card_eq_zero, Multiset.card_eq_zero] at hempty
        exact ⟨x₁, x₂, MultReachable.refl x₁, MultReachable.refl x₂,
          hx_adm₁, hx_adm₂, hempty.1.trans hempty.2.symm⟩
      · obtain ⟨p₀, hp₀⟩ := Multiset.exists_mem_of_ne_zero hempty
        let lam_ref := p₀.1
        have hlam_ref : 0 < lam_ref := by
          rw [Multiset.mem_add] at hp₀
          rcases hp₀ with h1 | h2
          · exact hx_adm₁.gamma_isAdmissible.scale_pos h1
          · exact hx_adm₂.gamma_isAdmissible.scale_pos h2
        let comm (p : ℝ × ℂ) : Prop :=
          ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * lam_ref
        let A₁ := x₁.gamma.factors.filter comm
        let B₁ := x₁.gamma.factors.filter (fun p ↦ ¬ comm p)
        let A₂ := x₂.gamma.factors.filter comm
        let B₂ := x₂.gamma.factors.filter (fun p ↦ ¬ comm p)
        have hf1_split : x₁.gamma.factors = A₁ + B₁ := (Multiset.filter_add_not comm _).symm
        have hf2_split : x₂.gamma.factors = A₂ + B₂ := (Multiset.filter_add_not comm _).symm
        have hp₀_comm : comm p₀ := ⟨1, 1, one_ne_zero, one_ne_zero, by simp [lam_ref]⟩
        have hA_ne : A₁ + A₂ ≠ 0 := by
          intro h0
          have hp₀A : p₀ ∈ A₁ + A₂ := by
            rw [Multiset.mem_add] at hp₀ ⊢
            rcases hp₀ with h1 | h2
            · exact Or.inl (Multiset.mem_filter.mpr ⟨h1, hp₀_comm⟩)
            · exact Or.inr (Multiset.mem_filter.mpr ⟨h2, hp₀_comm⟩)
          rw [h0] at hp₀A
          exact Multiset.notMem_zero p₀ hp₀A
        let S_A : Finset (ℝ × ℂ) := (A₁ + A₂).toFinset
        obtain ⟨B_prod, lam₀, hB_prod_ne, hlam₀_eq, hlam₀, hmult_S⟩ :=
          exists_common_divisor_of_commensurable S_A hlam_ref fun p hp ↦ by
            have hpA := Multiset.mem_toFinset.mp hp
            rw [Multiset.mem_add] at hpA
            rcases hpA with h1 | h2
            · exact (Multiset.mem_filter.mp h1).2
            · exact (Multiset.mem_filter.mp h2).2
        have hmult_mem : ∀ p ∈ A₁ + A₂, ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) * lam₀ = p.1 :=
          fun p hp ↦ hmult_S p (Multiset.mem_toFinset.mpr hp)
        obtain ⟨A₁', v₁, hreach₁, hadm_v₁, hpc_v₁, hf_v₁, hA₁'⟩ :=
          batch_multStep_commensurable lam₀ A₁ B₁ x₁ hx_adm₁ hf1_split
            fun p hp ↦ hmult_mem p (Multiset.mem_add.mpr (Or.inl hp))
        obtain ⟨A₂', v₂, hreach₂, hadm_v₂, hpc_v₂, hf_v₂, hA₂'⟩ :=
          batch_multStep_commensurable lam₀ A₂ B₂ x₂ hx_adm₂ hf2_split
            fun p hp ↦ hmult_mem p (Multiset.mem_add.mpr (Or.inr hp))
        have hred_v₁ : v₁.gamma.IsReduced := multReachable_isReduced hx_adm₁ hx_red₁ hreach₁
        have hred_v₂ : v₂.gamma.IsReduced := multReachable_isReduced hx_adm₂ hx_red₂ hreach₂
        have hB_incomm : ∀ q ∈ B₁ + B₂,
            ¬ ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * q.1 = (a : ℝ) * lam₀ := by
          intro q hq ⟨a, b, ha, hb, hab_q⟩
          have hnot : ¬ comm q := by
            rw [Multiset.mem_add] at hq
            rcases hq with h1 | h2
            · exact (Multiset.mem_filter.mp h1).2
            · exact (Multiset.mem_filter.mp h2).2
          apply hnot
          refine ⟨a, b * B_prod, ha, Nat.mul_ne_zero hb hB_prod_ne, ?_⟩
          rw [hlam₀_eq] at hab_q
          rw [Nat.cast_mul]
          have hB_real : (B_prod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_prod_ne
          calc ((b : ℝ) * (B_prod : ℝ)) * q.1 = (B_prod : ℝ) * ((b : ℝ) * q.1) := by ring
            _ = (B_prod : ℝ) * ((a : ℝ) * (lam_ref / (B_prod : ℝ))) := by rw [hab_q]
            _ = (a : ℝ) * lam_ref := by field_simp [hB_real]
        have hA_eq : A₁' = A₂' :=
          equal_scale_submultiset_eq hred_v₁ hred_v₂ hlam₀ hf_v₁ hf_v₂ hA₁' hA₂' hB_incomm
            fun z hz ↦ by rw [← hpc_v₁ z, ← hpc_v₂ z, hx_pc z hz]
        let w₁ : RationalGammaFactor :=
          { leadCoeff := v₁.leadCoeff, zeros := v₁.zeros, poles := v₁.poles
            gamma := { omega := v₁.gamma.omega, conductor := v₁.gamma.conductor, factors := B₁ } }
        let w₂ : RationalGammaFactor :=
          { leadCoeff := v₂.leadCoeff, zeros := v₂.zeros, poles := v₂.poles
            gamma := { omega := v₂.gamma.omega, conductor := v₂.gamma.conductor, factors := B₂ } }
        have hadm_w₁ : w₁.IsAdmissible :=
          (RationalGammaFactor.isAdmissible_def w₁).mpr ⟨hadm_v₁.leadCoeff_ne_zero,
            (GammaFactor.isAdmissible_def _).mpr
              ⟨hadm_v₁.gamma_isAdmissible.norm_omega, hadm_v₁.gamma_isAdmissible.conductor_pos,
               fun p hp ↦
                 ⟨hadm_v₁.gamma_isAdmissible.scale_pos
                    (by rw [hf_v₁]; exact Multiset.mem_add.mpr (Or.inr hp)),
                  hadm_v₁.gamma_isAdmissible.shift_re_nonneg
                    (by rw [hf_v₁]; exact Multiset.mem_add.mpr (Or.inr hp))⟩⟩⟩
        have hred_w₁ : w₁.gamma.IsReduced :=
          (GammaFactor.isReduced_def _).mpr ⟨hadm_w₁.gamma_isAdmissible, fun p hp ↦
            hred_v₁.shift_re_lt_one (by rw [hf_v₁]; exact Multiset.mem_add.mpr (Or.inr hp))⟩
        have hadm_w₂ : w₂.IsAdmissible :=
          (RationalGammaFactor.isAdmissible_def w₂).mpr ⟨hadm_v₂.leadCoeff_ne_zero,
            (GammaFactor.isAdmissible_def _).mpr
              ⟨hadm_v₂.gamma_isAdmissible.norm_omega, hadm_v₂.gamma_isAdmissible.conductor_pos,
               fun p hp ↦
                 ⟨hadm_v₂.gamma_isAdmissible.scale_pos
                    (by rw [hf_v₂]; exact Multiset.mem_add.mpr (Or.inr hp)),
                  hadm_v₂.gamma_isAdmissible.shift_re_nonneg
                    (by rw [hf_v₂]; exact Multiset.mem_add.mpr (Or.inr hp))⟩⟩⟩
        have hred_w₂ : w₂.gamma.IsReduced :=
          (GammaFactor.isReduced_def _).mpr ⟨hadm_w₂.gamma_isAdmissible, fun p hp ↦
            hred_v₂.shift_re_lt_one (by rw [hf_v₂]; exact Multiset.mem_add.mpr (Or.inr hp))⟩
        have hw_lt : w₁.gamma.factors.card + w₂.gamma.factors.card < N := by
          have hA_pos : 0 < A₁.card + A₂.card := by
            rw [← Multiset.card_add]
            exact Multiset.card_pos.mpr hA_ne
          have hcard1 : x₁.gamma.factors.card = A₁.card + B₁.card := by
            rw [hf1_split, Multiset.card_add]
          have hcard2 : x₂.gamma.factors.card = A₂.card + B₂.card := by
            rw [hf2_split, Multiset.card_add]
          change B₁.card + B₂.card < N
          omega
        have hw_pc : ∀ z ∉ Z, poleCount w₁.gamma z = poleCount w₂.gamma z := by
          intro z hz
          have hv_eq : poleCount v₁.gamma z = poleCount v₂.gamma z := by
            rw [← hpc_v₁ z, ← hpc_v₂ z, hx_pc z hz]
          have hv1_split : poleCount v₁.gamma z =
              (A₁'.filter fun p : ℝ × ℂ ↦ ∃ k : ℕ, (p.1 : ℂ) * z + p.2 = -(k : ℂ)).card +
                poleCount w₁.gamma z := by
            rw [poleCount_def, poleCount_def, hf_v₁, Multiset.filter_add, Multiset.card_add]
          have hv2_split : poleCount v₂.gamma z =
              (A₂'.filter fun p : ℝ × ℂ ↦ ∃ k : ℕ, (p.1 : ℂ) * z + p.2 = -(k : ℂ)).card +
                poleCount w₂.gamma z := by
            rw [poleCount_def, poleCount_def, hf_v₂, Multiset.filter_add, Multiset.card_add]
          rw [hv1_split, hv2_split, hA_eq] at hv_eq
          exact Nat.add_left_cancel hv_eq
        obtain ⟨w₁', w₂', hwr₁, hwr₂, hw_adm₁, hw_adm₂, hw_fac⟩ :=
          ih (w₁.gamma.factors.card + w₂.gamma.factors.card) hw_lt w₁ w₂ rfl
            hadm_w₁ hred_w₁ hadm_w₂ hred_w₂ hw_pc
        have hv1_eq_add : addFactors A₁' w₁ = v₁ := by
          ext <;> simp [addFactors, w₁, hf_v₁, add_comm]
        have hv2_eq_add : addFactors A₁' w₂ = v₂ := by
          ext <;> simp [addFactors, w₂, hf_v₂, hA_eq, add_comm]
        refine ⟨addFactors A₁' w₁', addFactors A₁' w₂',
          hreach₁.trans (hv1_eq_add ▸ multReachable_addFactors A₁' hwr₁),
          hreach₂.trans (hv2_eq_add ▸ multReachable_addFactors A₁' hwr₂),
          ?_, ?_, ?_⟩
        · refine (RationalGammaFactor.isAdmissible_def _).mpr ⟨hw_adm₁.leadCoeff_ne_zero,
            (GammaFactor.isAdmissible_def _).mpr
              ⟨hw_adm₁.gamma_isAdmissible.norm_omega, hw_adm₁.gamma_isAdmissible.conductor_pos,
               fun p hp ↦ ?_⟩⟩
          dsimp [addFactors] at hp
          rw [Multiset.mem_add] at hp
          rcases hp with hp | hp
          · exact ⟨hw_adm₁.gamma_isAdmissible.scale_pos hp,
              hw_adm₁.gamma_isAdmissible.shift_re_nonneg hp⟩
          · exact ⟨hadm_v₁.gamma_isAdmissible.scale_pos
                (by rw [hf_v₁]; exact Multiset.mem_add.mpr (Or.inl hp)),
              hadm_v₁.gamma_isAdmissible.shift_re_nonneg
                (by rw [hf_v₁]; exact Multiset.mem_add.mpr (Or.inl hp))⟩
        · refine (RationalGammaFactor.isAdmissible_def _).mpr ⟨hw_adm₂.leadCoeff_ne_zero,
            (GammaFactor.isAdmissible_def _).mpr
              ⟨hw_adm₂.gamma_isAdmissible.norm_omega, hw_adm₂.gamma_isAdmissible.conductor_pos,
               fun p hp ↦ ?_⟩⟩
          dsimp [addFactors] at hp
          rw [Multiset.mem_add] at hp
          rcases hp with hp | hp
          · exact ⟨hw_adm₂.gamma_isAdmissible.scale_pos hp,
              hw_adm₂.gamma_isAdmissible.shift_re_nonneg hp⟩
          · exact ⟨hadm_v₂.gamma_isAdmissible.scale_pos
                (by rw [hf_v₂, ← hA_eq]; exact Multiset.mem_add.mpr (Or.inl hp)),
              hadm_v₂.gamma_isAdmissible.shift_re_nonneg
                (by rw [hf_v₂, ← hA_eq]; exact Multiset.mem_add.mpr (Or.inl hp))⟩
        · dsimp [addFactors]
          rw [hw_fac]
  exact hgen _ u₁ u₂ rfl hadm₁ hred₁ hadm₂ hred₂ hpc

private lemma card_filter_eq_sum_count {α : Type*} [DecidableEq α] (m : Multiset α)
    (U : Finset α) (hm : ∀ x ∈ m, x ∈ U) (P : α → Prop) [DecidablePred P] :
    (m.filter P).card = ∑ q ∈ U, if P q then m.count q else 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have haU : a ∈ U := hm a (Multiset.mem_cons_self _ _)
    have hmU : ∀ x ∈ m, x ∈ U := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.filter_cons]
    split_ifs with ha
    · rw [Multiset.card_add, Multiset.card_singleton, Nat.add_comm, ih hmU]
      have hite : ∑ q ∈ U, (if P q then (if q = a then 1 else 0) else 0) = 1 := by
        calc ∑ q ∈ U, (if P q then (if q = a then 1 else 0) else 0)
            = ∑ q ∈ U, if q = a then 1 else 0 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hqa : q = a
              · subst hqa; simp [ha]
              · simp [hqa]
          _ = 1 := by simp [haU]
      calc (∑ q ∈ U, if P q then m.count q else 0) + 1
          = (∑ q ∈ U, if P q then m.count q else 0) +
              ∑ q ∈ U, (if P q then (if q = a then 1 else 0) else 0) := by rw [hite]
        _ = ∑ q ∈ U, ((if P q then m.count q else 0) +
              (if P q then (if q = a then 1 else 0) else 0)) := Finset.sum_add_distrib.symm
        _ = ∑ q ∈ U, if P q then (a ::ₘ m).count q else 0 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Multiset.count_cons]
              split_ifs <;> simp
    · rw [zero_add, ih hmU]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Multiset.count_cons]
      split_ifs with hP hqa
      · subst hqa; exact absurd hP ha
      · simp
      · rfl

private lemma multiset_eq_of_same_scale_poleCount_eq {h₁ h₂ : GammaFactor} {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (h1 : ∀ p ∈ h₁.factors, p.1 = lam₀)
    (h2 : ∀ p ∈ h₂.factors, p.1 = lam₀) (hpc : ∀ z : ℂ, poleCount h₁ z = poleCount h₂ z) :
    h₁.factors = h₂.factors := by
  classical
  by_contra hne
  let U : Finset (ℝ × ℂ) := (h₁.factors + h₂.factors).toFinset
  let D : Finset (ℝ × ℂ) := U.filter fun p ↦ h₁.factors.count p ≠ h₂.factors.count p
  have hD_ne : D.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hne
    ext p
    by_cases hpU : p ∈ U
    · by_contra hcnt
      have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hpU, hcnt⟩
      rw [h0] at hpD
      exact Finset.notMem_empty p hpD
    · rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at hpU
      rw [Multiset.count_eq_zero.mpr hpU.1, Multiset.count_eq_zero.mpr hpU.2]
  obtain ⟨p₀, hp₀D, hp₀_min⟩ := Finset.exists_min_image D (fun p : ℝ × ℂ ↦ p.2.re) hD_ne
  have hp₀U : p₀ ∈ U := (Finset.mem_filter.mp hp₀D).1
  have hp₀_lam : p₀.1 = lam₀ := by
    rw [Multiset.mem_toFinset, Multiset.mem_add] at hp₀U
    rcases hp₀U with hp | hp
    · exact h1 p₀ hp
    · exact h2 p₀ hp
  let z₀ : ℂ := -p₀.2 / (lam₀ : ℂ)
  let P : ℝ × ℂ → Prop := fun q ↦ ∃ k : ℕ, (q.1 : ℂ) * z₀ + q.2 = -(k : ℂ)
  have hlam₀_ne : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₀.ne'
  have hPp₀ : P p₀ := ⟨0, by dsimp [z₀]; rw [hp₀_lam]; field_simp [hlam₀_ne]; simp⟩
  have hrest_eq : ∀ q ∈ U, q ≠ p₀ → P q → h₁.factors.count q = h₂.factors.count q := by
    intro q hqU hq_ne ⟨k, hk⟩
    have hq_lam : q.1 = lam₀ := by
      rw [Multiset.mem_toFinset, Multiset.mem_add] at hqU
      rcases hqU with h | h <;> [exact h1 q h; exact h2 q h]
    have hdiff : q.2 - p₀.2 = -(k : ℂ) := by
      dsimp [z₀] at hk
      rw [hq_lam] at hk
      field_simp [hlam₀_ne] at hk
      linear_combination hk
    have hk_ne : k ≠ 0 := by
      intro hk0
      subst hk0
      simp only [Nat.cast_zero, neg_zero, sub_eq_zero] at hdiff
      exact hq_ne (Prod.ext (hq_lam.trans hp₀_lam.symm) hdiff)
    have hre_lt : q.2.re < p₀.2.re := by
      have hre := congr_arg Complex.re hdiff
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at hre
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      linarith
    by_contra hcnt
    have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hqU, hcnt⟩
    linarith [hp₀_min q hqD]
  have hc1 : poleCount h₁ z₀ = ∑ q ∈ U, if P q then h₁.factors.count q else 0 := by
    rw [poleCount_def]
    exact card_filter_eq_sum_count h₁.factors U
      (fun x hx ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx))) P
  have hc2 : poleCount h₂ z₀ = ∑ q ∈ U, if P q then h₂.factors.count q else 0 := by
    rw [poleCount_def]
    exact card_filter_eq_sum_count h₂.factors U
      (fun x hx ↦ Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hx))) P
  have hpc_eq := hpc z₀
  rw [hc1, hc2, ← Finset.add_sum_erase U _ hp₀U, ← Finset.add_sum_erase U _ hp₀U,
    ite_eq_left hPp₀, ite_eq_left hPp₀] at hpc_eq
  have hsum_erase :
      (∑ q ∈ U.erase p₀, if P q then h₁.factors.count q else 0) =
        ∑ q ∈ U.erase p₀, if P q then h₂.factors.count q else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq_ne, hqU⟩ := Finset.mem_erase.mp hq
    split_ifs with hPq
    · exact hrest_eq q hqU hq_ne hPq
    · rfl
  rw [hsum_erase] at hpc_eq
  exact (Finset.mem_filter.mp hp₀D).2 (Nat.add_right_cancel hpc_eq)

/-- Given two admissible `RationalGammaFactor`s $u_1, u_2$ whose underlying Gamma factors have
equal pole multiplicity `poleCount` everywhere on $\mathbb{C}$, if all scales $\lambda_j$ in
$u_1.\gamma$ are mutually commensurable ($\lambda_i / \lambda_j \in \mathbb{Q}$, i.e. $\gamma$-class
number $h_F = 1$), then forward applications of the Legendre–Gauss multiplication formula
(`MultReachable`) transform them into admissible `RationalGammaFactor`s $u_1', u_2'$ with
identical parameter multisets `u₁'.gamma.factors = u₂'.gamma.factors` (even without reducedness). -/
theorem exists_common_factors_of_commensurable {u₁ u₂ : RationalGammaFactor}
    (hadm₁ : u₁.IsAdmissible) (hadm₂ : u₂.IsAdmissible)
    (hcomm₁ : ∀ p ∈ u₁.gamma.factors, ∀ q ∈ u₁.gamma.factors,
      ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * q.1)
    (hpc : ∀ z : ℂ, poleCount u₁.gamma z = poleCount u₂.gamma z) :
    ∃ u₁' u₂' : RationalGammaFactor,
      MultReachable u₁ u₁' ∧ MultReachable u₂ u₂' ∧
      u₁'.IsAdmissible ∧ u₂'.IsAdmissible ∧
      u₁'.gamma.factors = u₂'.gamma.factors := by
  classical
  by_cases hzero : u₁.gamma.factors = 0
  · have hzero₂ : u₂.gamma.factors = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro q hq
      have hq_pos := hadm₂.gamma_isAdmissible.scale_pos hq
      have hq_ne : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      let z := -q.2 / (q.1 : ℂ)
      have hpc1 : poleCount u₁.gamma z = 0 := by simp [poleCount_def, hzero]
      have hmem2 : q ∈ u₂.gamma.factors.filter
          (fun p : ℝ × ℂ ↦ ∃ n : ℕ, (p.1 : ℂ) * z + p.2 = -(n : ℂ)) :=
        Multiset.mem_filter.mpr ⟨hq, ⟨0, by dsimp [z]; field_simp [hq_ne]; simp⟩⟩
      have hpc2_pos : 0 < poleCount u₂.gamma z := by
        rw [poleCount_def]
        exact Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hmem2; exact Multiset.notMem_zero _ hmem2
      have := hpc z
      omega
    exact ⟨u₁, u₂, MultReachable.refl u₁, MultReachable.refl u₂,
      hadm₁, hadm₂, hzero.trans hzero₂.symm⟩
  · obtain ⟨p₀, hp₀⟩ := Multiset.exists_mem_of_ne_zero hzero
    let lam_ref := p₀.1
    have hlam_ref : 0 < lam_ref := hadm₁.gamma_isAdmissible.scale_pos hp₀
    have hcomm_all : ∀ p ∈ (u₁.gamma.factors + u₂.gamma.factors).toFinset,
        ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * lam_ref := by
      intro p hp
      rw [Multiset.mem_toFinset, Multiset.mem_add] at hp
      rcases hp with hp | hp
      · exact hcomm₁ p hp p₀ hp₀
      · by_contra hinc
        let z : ℕ → ℂ := fun n ↦ (-(n : ℂ) - p.2) / (p.1 : ℂ)
        have hp_pos := hadm₂.gamma_isAdmissible.scale_pos hp
        have hp_ne : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
        have hinc' : ∀ q ∈ u₁.gamma.factors,
            ¬ ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * q.1 = (a : ℝ) * p.1 := by
          intro q hq ⟨a, b, ha, hb, hab⟩
          obtain ⟨c, d, hc, hd, hcd⟩ := hcomm₁ q hq p₀ hp₀
          apply hinc
          refine ⟨b * c, a * d, Nat.mul_ne_zero hb hc, Nat.mul_ne_zero ha hd, ?_⟩
          push_cast
          calc ((a : ℝ) * (d : ℝ)) * p.1 = (d : ℝ) * ((a : ℝ) * p.1) := by ring
            _ = (d : ℝ) * ((b : ℝ) * q.1) := by rw [hab]
            _ = (b : ℝ) * ((d : ℝ) * q.1) := by ring
            _ = (b : ℝ) * ((c : ℝ) * lam_ref) := by rw [hcd]
            _ = ((b : ℝ) * (c : ℝ)) * lam_ref := by ring
        let S₁ : Finset (ℝ × ℂ) := u₁.gamma.factors.toFinset
        have hbound : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ q ∈ u₁.gamma.factors,
            ¬ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ) := by
          have hfun : ∀ q : ℝ × ℂ, ∃ N_q : ℕ, q ∈ S₁ → ∀ n ≥ N_q,
              ¬ ∃ k : ℕ, (q.1 : ℂ) * z n + q.2 = -(k : ℂ) := by
            intro q
            by_cases hqS : q ∈ S₁
            · have hq := Multiset.mem_toFinset.mp hqS
              obtain ⟨N_q, hNq⟩ := exists_nat_not_pole_of_incommensurable hp_pos p.2
                (hadm₁.gamma_isAdmissible.scale_pos hq) (hinc' q hq)
              exact ⟨N_q, fun _ ↦ hNq⟩
            · exact ⟨0, fun h ↦ absurd h hqS⟩
          choose N_fun hN_fun using hfun
          refine ⟨S₁.sup N_fun, fun n hn q hq ↦ ?_⟩
          have hqS := Multiset.mem_toFinset.mpr hq
          exact hN_fun q hqS n (le_trans (Finset.le_sup hqS) hn)
        obtain ⟨N₁, hN₁⟩ := hbound
        have hpc1 : poleCount u₁.gamma (z N₁) = 0 := by
          rw [poleCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
          exact fun q hq ↦ hN₁ N₁ le_rfl q hq
        have hmem2 : p ∈ u₂.gamma.factors.filter
            (fun q : ℝ × ℂ ↦ ∃ k : ℕ, (q.1 : ℂ) * z N₁ + q.2 = -(k : ℂ)) :=
          Multiset.mem_filter.mpr ⟨hp, ⟨N₁, by dsimp [z]; field_simp [hp_ne]; ring⟩⟩
        have hpc2_pos : 0 < poleCount u₂.gamma (z N₁) := by
          rw [poleCount_def]
          exact Multiset.card_pos.mpr fun h0 ↦ by
            rw [h0] at hmem2
            exact Multiset.notMem_zero _ hmem2
        have := hpc (z N₁)
        omega
    obtain ⟨_, lam₀, _, _, hlam₀, hmult_S⟩ :=
      exists_common_divisor_of_commensurable (u₁.gamma.factors + u₂.gamma.factors).toFinset
        hlam_ref hcomm_all
    obtain ⟨A₁', v₁, hreach₁, hadm_v₁, hpc_v₁, hf_v₁, hA₁'⟩ :=
      batch_multStep_commensurable lam₀ u₁.gamma.factors 0 u₁ hadm₁ (add_zero _).symm
        fun p hp ↦ hmult_S p (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hp)))
    obtain ⟨A₂', v₂, hreach₂, hadm_v₂, hpc_v₂, hf_v₂, hA₂'⟩ :=
      batch_multStep_commensurable lam₀ u₂.gamma.factors 0 u₂ hadm₂ (add_zero _).symm
        fun p hp ↦ hmult_S p (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hp)))
    rw [add_zero] at hf_v₁ hf_v₂
    have hfac_eq : v₁.gamma.factors = v₂.gamma.factors :=
      multiset_eq_of_same_scale_poleCount_eq hlam₀
        (fun q hq ↦ hA₁' q (by rwa [← hf_v₁])) (fun q hq ↦ hA₂' q (by rwa [← hf_v₂]))
        fun z ↦ by rw [← hpc_v₁ z, ← hpc_v₂ z, hpc z]
    exact ⟨v₁, v₂, hreach₁, hreach₂, hadm_v₁, hadm_v₂, hfac_eq⟩

end Papers.arxiv_2603_13889
