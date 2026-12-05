module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletUniqueness

/-!
# Continuous Dependence of Dirichlet Free Boundaries on Boundary Data

Formalizes `Corollary 1.1` and the right-limit free-boundary convergence step of
`Proposition 1.3` in Section 1.3 of `EPanov1.tex` (`arXiv:2608.10732`).

## Main declarations

- `Papers.arxiv_2608_10732.dirichletPotential_le_of_uD_le`: monotonicity of `dirichletPotential`
  in the boundary temperature `u_D`.
- `Papers.arxiv_2608_10732.continuousOn_dirichletJumpEqs`: joint continuity of the Stefan jump
  residuals `dirichletJumpEqs p n u_D ξ j` on `ℝ × stefanCone n`.
- `Papers.arxiv_2608_10732.continuousOn_dirichletMinimizer`: continuity of the free-boundary
  vector `dirichletMinimizer p n` with respect to `u_D ∈ (u_n, u_{n+1}]` (`Corollary 1.1`).
- `Papers.arxiv_2608_10732.tendsto_dirichletMinimizer_right_u`: right-limit convergence of
  `dirichletMinimizer p (m + 1) u_D` as `u_D → u_{m+1}+` to `(dirichletMinimizer p m u_{m+1}, 0)`
  (`Proposition 1.3` step).

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1.3, `Corollary 1.1`: `continuousOn_dirichletMinimizer`.
- Section 1.3, `Proposition 1.3`: `tendsto_dirichletMinimizer_right_u`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Monotonicity of `dirichletPotential` in `uD` and continuity of `dirichletJumpEqs` -/

/-- For fixed `ξ ∈ stefanCone n`, `uD ↦ dirichletPotential p n uD ξ` is monotone on `[p.u n, ∞)`. -/
theorem dirichletPotential_le_of_uD_le (p : StefanParams) (n : ℕ) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) {ξ : Fin n → ℝ} (hξ : ξ ∈ stefanCone n) :
    dirichletPotential p n u₁ ξ ≤ dirichletPotential p n u₂ ξ := by
  cases n with
  | zero => simp
  | succ m =>
    rw [dirichletPotential_def, dirichletPotential_def]
    have hp : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    have hlt : stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
    have hlog : Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) ≤ 0 :=
      (Real.log_neg hp hlt).le
    have hk : 0 ≤ p.k (m + 1) := (p.k_pos (m + 1)).le
    have hmul : p.k (m + 1) * (u₁ - p.u (m + 1)) *
        Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) ≥
      p.k (m + 1) * (u₂ - p.u (m + 1)) *
        Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := by
      have h1 : p.k (m + 1) * (u₁ - p.u (m + 1)) ≤ p.k (m + 1) * (u₂ - p.u (m + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hk
      exact mul_le_mul_of_nonpos_right h1 hlog
    linarith

/-- Continuity of `(uD, ξ) ↦ dirichletJumpEqs p n uD ξ j` on `ℝ × stefanCone n`. -/
theorem continuousOn_dirichletJumpEqs (p : StefanParams) (n : ℕ) (j : Fin n) :
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ dirichletJumpEqs p n q.1 q.2 j)
      (Set.univ ×ˢ stefanCone n) := by
  have heq : (fun q : ℝ × (Fin n → ℝ) ↦ dirichletJumpEqs p n q.1 q.2 j) =
      fun q ↦
        let uNext := if j.val + 1 = n then q.1 else p.u (j.val + 2)
        let fNext := if h : j.val + 1 < n then
          stefanF (q.2 ⟨j.val + 1, h⟩ / p.a (j.val + 1)) else 0
        p.d (j.val + 1) * q.2 j / 2 +
          p.k (j.val + 1) * (uNext - p.u (j.val + 1)) * deriv stefanF (q.2 j / p.a (j.val + 1)) /
            (p.a (j.val + 1) * (fNext - stefanF (q.2 j / p.a (j.val + 1)))) -
          p.k j.val * (p.u (j.val + 1) - p.u j.val) * deriv stefanF (q.2 j / p.a j.val) /
            (p.a j.val * (lowerF p q.2 j - upperF p q.2 j)) := by
    ext q; exact dirichletJumpEqs_def p n q.1 q.2 j
  rw [heq]
  have hderiv_cont : Continuous (deriv stefanF) := by
    have : deriv stefanF = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) :=
      funext deriv_stefanF
    rw [this]; fun_prop
  refine (ContinuousOn.add ?_ (ContinuousOn.div ?_ ?_ ?_)).sub (ContinuousOn.div ?_ ?_ ?_)
  · fun_prop
  · by_cases h1 : j.val + 1 = n <;> simp only [h1, ↓reduceIte] <;> fun_prop
  · by_cases h2 : j.val + 1 < n
    · simp only [h2, ↓reduceDIte]; fun_prop
    · simp only [h2, ↓reduceDIte]; fun_prop
  · intro q hq
    have hapos : p.a (j.val + 1) ≠ 0 := (p.a_pos (j.val + 1)).ne'
    by_cases h2 : j.val + 1 < n
    · simp only [h2, ↓reduceDIte]
      have hlt : q.2 ⟨j.val + 1, h2⟩ < q.2 j :=
        hq.2.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      have hflt : stefanF (q.2 ⟨j.val + 1, h2⟩ / p.a (j.val + 1)) <
          stefanF (q.2 j / p.a (j.val + 1)) :=
        strictMono_stefanF (div_lt_div_of_pos_right hlt (p.a_pos (j.val + 1)))
      exact mul_ne_zero hapos (sub_ne_zero.mpr hflt.ne)
    · simp only [h2, ↓reduceDIte]
      have hpos : 0 < stefanF (q.2 j / p.a (j.val + 1)) :=
        stefanF_pos (div_pos (hq.2.2 j) (p.a_pos (j.val + 1)))
      exact mul_ne_zero hapos (sub_ne_zero.mpr hpos.ne)
  · fun_prop
  · rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      have : (fun q : ℝ × (Fin n → ℝ) ↦ p.a 0 * (lowerF p q.2 ⟨0, hjv⟩ - upperF p q.2 ⟨0, hjv⟩)) =
          fun q ↦ p.a 0 * (stefanF (q.2 ⟨0, hjv⟩ / p.a 0) - 1) := by
        ext q; rw [lowerF_eq, upperF_zero]
      rw [this]; fun_prop
    | succ m =>
      have : (fun q : ℝ × (Fin n → ℝ) ↦
          p.a (m + 1) * (lowerF p q.2 ⟨m + 1, hjv⟩ - upperF p q.2 ⟨m + 1, hjv⟩)) =
          fun q ↦ p.a (m + 1) * (stefanF (q.2 ⟨m + 1, hjv⟩ / p.a (m + 1)) -
            stefanF (q.2 ⟨m, Nat.lt_of_succ_lt hjv⟩ / p.a (m + 1))) := by
        ext q; rw [lowerF_eq, upperF_succ]
      rw [this]; fun_prop
  · intro q hq
    have hapos : p.a j.val ≠ 0 := (p.a_pos j.val).ne'
    have hdiff : upperF p q.2 j - lowerF p q.2 j ≠ 0 :=
      (upperF_sub_lowerF_pos p hq.2.1 j).ne'
    exact mul_ne_zero hapos (by intro h; apply hdiff; linarith)

/-! ### `Corollary 1.1`: Continuity of `dirichletMinimizer` on `(u_n, u_{n+1}]` -/

/-- `Corollary 1.1`: the free-boundary parameter vector
`dirichletMinimizer p n uD` depends continuously on `uD ∈ (p.u n, p.u (n + 1)]`. -/
theorem continuousOn_dirichletMinimizer (p : StefanParams) (n : ℕ) :
    ContinuousOn (dirichletMinimizer p n) (Set.Ioc (p.u n) (p.u (n + 1))) := by
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀
  rw [← Metric.tendsto_nhdsWithin_nhds]
  refine tendsto_of_subseq_tendsto fun u hu_tendsto ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu_tendsto).2
  have hu_lim : Tendsto u atTop (𝓝 u₀) :=
    (tendsto_nhdsWithin_iff.mp hu_tendsto).1
  let uLo : ℝ := (p.u n + u₀) / 2
  have huLo_gt : p.u n < uLo := by dsimp only [uLo]; linarith [hu₀.1]
  have huLo_lt : uLo < u₀ := by dsimp only [uLo]; linarith [hu₀.1]
  let uHi : ℝ := p.u (n + 1)
  have huHi_gt : p.u n < uHi := p.u_lt_succ n
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hu_lim (u₀ - uLo) (sub_pos.mpr huLo_lt))
  let N : ℕ := max N₀ N₁
  let v : ℕ → ℝ := fun r ↦ u (r + N)
  have hv_mem : ∀ r : ℕ, v r ∈ Set.Ioc (p.u n) (p.u (n + 1)) :=
    fun r ↦ hN₀ (r + N) ((le_max_left N₀ N₁).trans (Nat.le_add_left N r))
  have hv_lim : Tendsto v atTop (𝓝 u₀) :=
    hu_lim.comp (tendsto_add_atTop_nat N)
  let c : ℝ := dirichletPotential p n uHi (dirichletMinimizer p n uHi)
  let K : Set (Fin n → ℝ) := {ξ ∈ stefanCone n | dirichletPotential p n uLo ξ ≤ c}
  have hK_compact : IsCompact K := isCompact_dirichletSublevel p n huLo_gt c
  let y : ℕ → Fin n → ℝ := fun r ↦ dirichletMinimizer p n (v r)
  have hy_mem : ∀ r : ℕ, y r ∈ K := by
    intro r
    have hdist : |v r - u₀| < u₀ - uLo := by
      simpa [Real.dist_eq] using hN₁ (r + N) ((le_max_right N₀ N₁).trans (Nat.le_add_left N r))
    have huLo_le : uLo ≤ v r := by linarith [(abs_lt.mp hdist).1]
    have hur_le : v r ≤ uHi := (hv_mem r).2
    have hξr : dirichletMinimizer p n (v r) ∈ stefanCone n :=
      dirichletMinimizer_mem_stefanCone p n (v r)
    refine ⟨hξr, ?_⟩
    calc
      dirichletPotential p n uLo (dirichletMinimizer p n (v r))
        ≤ dirichletPotential p n (v r) (dirichletMinimizer p n (v r)) :=
          dirichletPotential_le_of_uD_le p n huLo_le hξr
      _ ≤ dirichletPotential p n (v r) (dirichletMinimizer p n uHi) :=
          dirichletMinimizer_isMinOn p n (hv_mem r).1
            (dirichletMinimizer_mem_stefanCone p n uHi)
      _ ≤ c :=
          dirichletPotential_le_of_uD_le p n hur_le
            (dirichletMinimizer_mem_stefanCone p n uHi)
  obtain ⟨ξStar, hξStar_K, ψ, hψ_mono, hψ_lim⟩ := hK_compact.tendsto_subseq hy_mem
  have hjumpStar : ∀ j : Fin n, dirichletJumpEqs p n u₀ ξStar j = 0 := by
    intro j
    have hpair : Tendsto (fun k : ℕ ↦ (v (ψ k), y (ψ k))) atTop (𝓝 (u₀, ξStar)) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds hψ_lim
    have hcont_at : ContinuousWithinAt
        (fun q : ℝ × (Fin n → ℝ) ↦ dirichletJumpEqs p n q.1 q.2 j)
        (Set.univ ×ˢ stefanCone n) (u₀, ξStar) :=
      continuousOn_dirichletJumpEqs p n j (u₀, ξStar) ⟨Set.mem_univ _, hξStar_K.1⟩
    have hlim_jump : Tendsto (fun k : ℕ ↦ dirichletJumpEqs p n (v (ψ k)) (y (ψ k)) j)
        atTop (𝓝 (dirichletJumpEqs p n u₀ ξStar j)) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall fun k ↦ ⟨Set.mem_univ _, (hy_mem (ψ k)).1⟩))
    have hzero_k : ∀ k : ℕ, dirichletJumpEqs p n (v (ψ k)) (y (ψ k)) j = 0 :=
      fun k ↦ dirichletMinimizer_jumpEqs_zero p n (hv_mem (ψ k)).1 j
    exact tendsto_nhds_unique hlim_jump (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
      (hzero_k k).symm))
  have hξStar_eq : ξStar = dirichletMinimizer p n u₀ :=
    (dirichletMinimizer_eq_of_jumpEqs_zero p n hu₀.1 hξStar_K.1 hjumpStar).symm
  refine ⟨fun k ↦ ψ k + N, ?_⟩
  rw [← hξStar_eq]
  exact hψ_lim

private lemma continuousWithinAt_dirichletJumpEqs_of_lt (p : StefanParams) (n : ℕ) (j : Fin n)
    (hj : j.val + 1 < n) (uStar : ℝ) {ξStar : Fin n → ℝ} (hξStar : StrictAnti ξStar) :
    ContinuousWithinAt
      (fun q : ℝ × (Fin n → ℝ) ↦ dirichletJumpEqs p n q.1 q.2 j)
      (Set.univ ×ˢ {η : Fin n → ℝ | StrictAnti η}) (uStar, ξStar) := by
  have heq : (fun q : ℝ × (Fin n → ℝ) ↦ dirichletJumpEqs p n q.1 q.2 j) =
      fun q ↦
        let uNext := if j.val + 1 = n then q.1 else p.u (j.val + 2)
        p.d (j.val + 1) * q.2 j / 2 +
          p.k (j.val + 1) * (uNext - p.u (j.val + 1)) *
            deriv stefanF (q.2 j / p.a (j.val + 1)) /
            (p.a (j.val + 1) *
              (stefanF (q.2 ⟨j.val + 1, hj⟩ / p.a (j.val + 1)) -
                stefanF (q.2 j / p.a (j.val + 1)))) -
          p.k j.val * (p.u (j.val + 1) - p.u j.val) *
            deriv stefanF (q.2 j / p.a j.val) /
            (p.a j.val * (lowerF p q.2 j - upperF p q.2 j)) := by
    ext q
    rw [dirichletJumpEqs_def]
    simp only [hj, ↓reduceDIte]
  rw [heq]
  have hderiv_cont : Continuous (deriv stefanF) := by
    have : deriv stefanF = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 4) :=
      funext deriv_stefanF
    rw [this]; fun_prop
  refine ContinuousOn.continuousWithinAt ?_ ⟨Set.mem_univ _, hξStar⟩
  refine (ContinuousOn.add ?_ (ContinuousOn.div ?_ ?_ ?_)).sub (ContinuousOn.div ?_ ?_ ?_)
  · fun_prop
  · by_cases h1 : j.val + 1 = n <;> simp only [h1, ↓reduceIte] <;> fun_prop
  · fun_prop
  · intro q hq
    have hapos : p.a (j.val + 1) ≠ 0 := (p.a_pos (j.val + 1)).ne'
    have hlt : q.2 ⟨j.val + 1, hj⟩ < q.2 j :=
      hq.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
    have hflt : stefanF (q.2 ⟨j.val + 1, hj⟩ / p.a (j.val + 1)) <
        stefanF (q.2 j / p.a (j.val + 1)) :=
      strictMono_stefanF (div_lt_div_of_pos_right hlt (p.a_pos (j.val + 1)))
    exact mul_ne_zero hapos (sub_ne_zero.mpr hflt.ne)
  · fun_prop
  · rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      have : (fun q : ℝ × (Fin n → ℝ) ↦
          p.a 0 * (lowerF p q.2 ⟨0, hjv⟩ - upperF p q.2 ⟨0, hjv⟩)) =
          fun q ↦ p.a 0 * (stefanF (q.2 ⟨0, hjv⟩ / p.a 0) - 1) := by
        ext q; rw [lowerF_eq, upperF_zero]
      rw [this]; fun_prop
    | succ r =>
      have : (fun q : ℝ × (Fin n → ℝ) ↦
          p.a (r + 1) * (lowerF p q.2 ⟨r + 1, hjv⟩ - upperF p q.2 ⟨r + 1, hjv⟩)) =
          fun q ↦ p.a (r + 1) * (stefanF (q.2 ⟨r + 1, hjv⟩ / p.a (r + 1)) -
            stefanF (q.2 ⟨r, Nat.lt_of_succ_lt hjv⟩ / p.a (r + 1))) := by
        ext q; rw [lowerF_eq, upperF_succ]
      rw [this]; fun_prop
  · intro q hq
    have hapos : p.a j.val ≠ 0 := (p.a_pos j.val).ne'
    have hdiff : upperF p q.2 j - lowerF p q.2 j ≠ 0 :=
      (upperF_sub_lowerF_pos p hq.2 j).ne'
    exact mul_ne_zero hapos (by intro h; apply hdiff; linarith)

/-! ### `Proposition 1.3`: Right-limit convergence at `u_{m+1}` -/

/-- Right-limit convergence (`Proposition 1.3` step): as `uD → p.u (m + 1)` from the right within
`(p.u (m + 1), p.u (m + 2)]`, `dirichletMinimizer p (m + 1) uD` converges to the vector whose
first `m` coordinates are `dirichletMinimizer p m (p.u (m + 1))` and last coordinate is `0`. -/
theorem tendsto_dirichletMinimizer_right_u (p : StefanParams) (m : ℕ) :
    Tendsto (dirichletMinimizer p (m + 1))
      (𝓝[Set.Ioc (p.u (m + 1)) (p.u (m + 2))] (p.u (m + 1)))
      (𝓝 (Fin.snoc (dirichletMinimizer p m (p.u (m + 1))) 0)) := by
  refine tendsto_of_subseq_tendsto fun u hu_tendsto ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu_tendsto).2
  have hu_lim : Tendsto u atTop (𝓝 (p.u (m + 1))) :=
    (tendsto_nhdsWithin_iff.mp hu_tendsto).1
  let v : ℕ → ℝ := fun r ↦ u (r + N₀)
  have hv_mem : ∀ r : ℕ, v r ∈ Set.Ioc (p.u (m + 1)) (p.u (m + 2)) :=
    fun r ↦ hN₀ (r + N₀) (Nat.le_add_left N₀ r)
  have hv_lim : Tendsto v atTop (𝓝 (p.u (m + 1))) :=
    hu_lim.comp (tendsto_add_atTop_nat N₀)
  let uHi : ℝ := p.u (m + 2)
  have huHi_gt : p.u (m + 1) < uHi := p.u_lt_succ (m + 1)
  let c : ℝ := dirichletPotential p (m + 1) uHi (dirichletMinimizer p (m + 1) uHi)
  have hc_pos : 0 < c :=
    dirichletPotential_pos p (Nat.succ_pos m) huHi_gt
      (dirichletMinimizer_mem_stefanCone p (m + 1) uHi)
  let r₂ : ℝ := p.a 0 * stefanFInv (1 - Real.exp (-c / (p.k 0 * (p.u 1 - p.u 0))))
  let δ : ℕ → ℝ := fun i ↦ p.a i * Real.exp (-c / (p.k i * (p.u (i + 1) - p.u i)))
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ mul_pos (p.a_pos i) (Real.exp_pos _)
  let K : Set (Fin (m + 1) → ℝ) :=
    {ξ | 0 ≤ ξ ⟨m, Nat.lt_succ_self m⟩ ∧ ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂ ∧
      ∀ (i : ℕ) (hi : i + 1 < m + 1),
        δ (i + 1) ≤ ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩}
  have hK_sub : K ⊆ nonnegStefanCone (m + 1) := by
    intro ξ ⟨h0, _, hsep⟩
    have hstep : ∀ (k : ℕ) (i : ℕ) (hi : i + k + 1 < m + 1),
        ξ ⟨i + k + 1, hi⟩ < ξ ⟨i, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have h1 := hsep i hi
        have h2 := hδ_pos (i + 1)
        linarith
      | succ k ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := hsep (i + k + 1) hi
        have h3 := hδ_pos (i + k + 1 + 1)
        have hfin : (⟨i + (k + 1) + 1, hi⟩ : Fin (m + 1)) = ⟨i + k + 1 + 1, hi⟩ := by
          ext; simp only; omega
        rw [hfin]
        linarith
    have hanti : StrictAnti ξ := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
      have hb : b = ⟨a.val + k + 1, by omega⟩ := by ext; simp only; omega
      rw [hb]
      exact hstep k a.val (by omega)
    refine ⟨hanti, fun i ↦ ?_⟩
    have hle : ξ ⟨m, Nat.lt_succ_self m⟩ ≤ ξ i :=
      hanti.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt))
    linarith
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|r₂|, fun ξ hξ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    have hanti := (hK_sub hξ).1
    have hlo : 0 ≤ ξ i := (hK_sub hξ).2 i
    have hhi : ξ i ≤ r₂ :=
      (hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans hξ.2.1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [abs_nonneg r₂], hhi.trans (le_abs_self r₂)⟩
  have hK_closed : IsClosed K := by
    have heq : K =
        {ξ : Fin (m + 1) → ℝ | 0 ≤ ξ ⟨m, Nat.lt_succ_self m⟩} ∩
        {ξ : Fin (m + 1) → ℝ | ξ ⟨0, Nat.succ_pos m⟩ ≤ r₂} ∩
        ⋂ q : {i : ℕ // i + 1 < m + 1},
          {ξ : Fin (m + 1) → ℝ |
            δ (q.1 + 1) ≤ ξ ⟨q.1, Nat.lt_of_succ_lt q.2⟩ - ξ ⟨q.1 + 1, q.2⟩} := by
      ext ξ
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      tauto
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_iInter fun q ↦ ?_)
    · exact isClosed_le continuous_const (continuous_apply _)
    · exact isClosed_le (continuous_apply _) continuous_const
    · exact isClosed_le continuous_const ((continuous_apply _).sub (continuous_apply _))
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hy_mem : ∀ r : ℕ, dirichletMinimizer p (m + 1) (v r) ∈ K := by
    intro r
    set ξ := dirichletMinimizer p (m + 1) (v r)
    have hξ : ξ ∈ stefanCone (m + 1) := dirichletMinimizer_mem_stefanCone p (m + 1) (v r)
    have hEc : dirichletPotential p (m + 1) (v r) ξ ≤ c :=
      (dirichletMinimizer_isMinOn p (m + 1) (hv_mem r).1
        (dirichletMinimizer_mem_stefanCone p (m + 1) uHi)).trans
        (dirichletPotential_le_of_uD_le p (m + 1) (hv_mem r).2
          (dirichletMinimizer_mem_stefanCone p (m + 1) uHi))
    have hterm_le : ∀ i : Fin (m + 1),
        -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ i - lowerF p ξ i)) ≤ c := by
      intro i
      have hle_sum : -(p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ i - lowerF p ξ i)) ≤
          -∑ j : Fin (m + 1), p.k j.val * (p.u (j.val + 1) - p.u j.val) *
            Real.log (upperF p ξ j - lowerF p ξ j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.single_le_sum (fun j _ ↦ (phaseLogTerm_pos p hξ j).le) (Finset.mem_univ i)
      have hlast_nn : 0 ≤ -(p.k (m + 1) * (v r - p.u (m + 1)) *
          Real.log (stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))) := by
        have hp : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
          stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
        have hlt := stefanF_lt_one (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
        have hlog := (Real.log_neg hp hlt).le
        have hku : 0 < p.k (m + 1) * (v r - p.u (m + 1)) :=
          mul_pos (p.k_pos (m + 1)) (sub_pos.mpr (hv_mem r).1)
        nlinarith
      have hquad_nn : 0 ≤ (∑ j : Fin (m + 1), p.d (j.val + 1) * (ξ j) ^ 2) / 4 := by
        refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
        exact mul_nonneg (p.d_nonneg (j.val + 1) (Nat.succ_pos j.val)) (sq_nonneg _)
      rw [dirichletPotential_def] at hEc
      linarith
    refine ⟨(hξ.2 _).le, ?_, ?_⟩
    · have h0 := hterm_le ⟨0, Nat.succ_pos m⟩
      rw [upperF_zero, lowerF_eq] at h0
      have hc₀ : 0 < p.k 0 * (p.u 1 - p.u 0) := mul_pos (p.k_pos 0) (p.u_sub_pos 0)
      have hdiff_pos : 0 < 1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
        sub_pos.mpr (stefanF_lt_one _)
      have hlog : -c / (p.k 0 * (p.u 1 - p.u 0)) ≤
          Real.log (1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0)) := by
        rw [div_le_iff₀ hc₀]; linarith
      have hexp : Real.exp (-c / (p.k 0 * (p.u 1 - p.u 0))) ≤
          1 - stefanF (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) :=
        (Real.le_log_iff_exp_le hdiff_pos).mp hlog
      have hexp_lt : Real.exp (-c / (p.k 0 * (p.u 1 - p.u 0))) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hc₀)
      have hmem : 1 - Real.exp (-c / (p.k 0 * (p.u 1 - p.u 0))) ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith, by linarith [Real.exp_pos (-c / (p.k 0 * (p.u 1 - p.u 0)))]⟩
      have hinv : ξ ⟨0, Nat.succ_pos m⟩ / p.a 0 ≤
          stefanFInv (1 - Real.exp (-c / (p.k 0 * (p.u 1 - p.u 0)))) :=
        not_lt.mp fun hgt ↦ not_lt.mpr (by linarith [hexp]) ((stefanFInv_lt_iff hmem).mp hgt)
      calc
        ξ ⟨0, Nat.succ_pos m⟩ = p.a 0 * (ξ ⟨0, Nat.succ_pos m⟩ / p.a 0) := by
          field_simp [(p.a_pos 0).ne']
        _ ≤ r₂ := mul_le_mul_of_nonneg_left hinv (p.a_pos 0).le
    · intro i hi
      have hterm := hterm_le ⟨i + 1, hi⟩
      rw [upperF_succ, lowerF_eq] at hterm
      have hci : 0 < p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)) :=
        mul_pos (p.k_pos (i + 1)) (p.u_sub_pos (i + 1))
      have hlt_div : ξ ⟨i + 1, hi⟩ / p.a (i + 1) <
          ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1) :=
        div_lt_div_of_pos_right (hξ.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) (p.a_pos (i + 1))
      have hdiff_pos : 0 < stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
          stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1)) :=
        sub_pos.mpr (strictMono_stefanF hlt_div)
      have hlog : -c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1))) ≤
          Real.log (stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
            stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1))) := by
        rw [div_le_iff₀ hci]; linarith
      have hexp : Real.exp (-c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) ≤
          stefanF (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1)) -
            stefanF (ξ ⟨i + 1, hi⟩ / p.a (i + 1)) :=
        (Real.le_log_iff_exp_le hdiff_pos).mp hlog
      have hdiff_le := stefanF_sub_le hlt_div.le
      have hle_div : (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1) ≥
          Real.exp (-c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) := by
        linarith [show ξ ⟨i, Nat.lt_of_succ_lt hi⟩ / p.a (i + 1) -
          ξ ⟨i + 1, hi⟩ / p.a (i + 1) =
          (ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1) by ring]
      calc
        δ (i + 1) = p.a (i + 1) *
            Real.exp (-c / (p.k (i + 1) * (p.u (i + 2) - p.u (i + 1)))) := rfl
        _ ≤ p.a (i + 1) *
            ((ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩) / p.a (i + 1)) :=
          mul_le_mul_of_nonneg_left hle_div (p.a_pos (i + 1)).le
        _ = ξ ⟨i, Nat.lt_of_succ_lt hi⟩ - ξ ⟨i + 1, hi⟩ := by
          field_simp [(p.a_pos (i + 1)).ne']
  obtain ⟨ξStar, hξStar_K, ψ, hψ_mono, hψ_lim⟩ := hK_compact.tendsto_subseq hy_mem
  have hξStar_cone : ξStar ∈ nonnegStefanCone (m + 1) := hK_sub hξStar_K
  have hlast_zero : ξStar ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    by_contra hne
    have hlast_pos : 0 < ξStar ⟨m, Nat.lt_succ_self m⟩ :=
      lt_of_le_of_ne (hξStar_cone.2 _) (Ne.symm hne)
    have hξStar_open : ξStar ∈ stefanCone (m + 1) := by
      refine ⟨hξStar_cone.1, fun i ↦ ?_⟩
      have hle : ξStar ⟨m, Nat.lt_succ_self m⟩ ≤ ξStar i :=
        hξStar_cone.1.antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt))
      linarith
    have hpair : Tendsto (fun k : ℕ ↦ (v (ψ k), dirichletMinimizer p (m + 1) (v (ψ k))))
        atTop (𝓝 (p.u (m + 1), ξStar)) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds hψ_lim
    have hcont_at : ContinuousWithinAt
        (fun q : ℝ × (Fin (m + 1) → ℝ) ↦
          dirichletJumpEqs p (m + 1) q.1 q.2 ⟨m, Nat.lt_succ_self m⟩)
        (Set.univ ×ˢ stefanCone (m + 1)) (p.u (m + 1), ξStar) :=
      continuousOn_dirichletJumpEqs p (m + 1) ⟨m, Nat.lt_succ_self m⟩
        (p.u (m + 1), ξStar) ⟨Set.mem_univ _, hξStar_open⟩
    have hlim_jump : Tendsto (fun k : ℕ ↦
        dirichletJumpEqs p (m + 1) (v (ψ k)) (dirichletMinimizer p (m + 1) (v (ψ k)))
          ⟨m, Nat.lt_succ_self m⟩)
        atTop (𝓝 (dirichletJumpEqs p (m + 1) (p.u (m + 1)) ξStar ⟨m, Nat.lt_succ_self m⟩)) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall fun k ↦
          ⟨Set.mem_univ _, dirichletMinimizer_mem_stefanCone p (m + 1) (v (ψ k))⟩))
    have hjump_m :
        dirichletJumpEqs p (m + 1) (p.u (m + 1)) ξStar ⟨m, Nat.lt_succ_self m⟩ = 0 :=
      tendsto_nhds_unique hlim_jump (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
        (dirichletMinimizer_jumpEqs_zero p (m + 1) (hv_mem (ψ k)).1
          ⟨m, Nat.lt_succ_self m⟩).symm))
    rw [dirichletJumpEqs_def] at hjump_m
    simp only [lt_irrefl (m + 1), ↓reduceDIte, ↓reduceIte, sub_self, mul_zero, zero_mul, zero_div,
      add_zero] at hjump_m
    have hd_nn : 0 ≤ p.d (m + 1) * ξStar ⟨m, Nat.lt_succ_self m⟩ / 2 :=
      div_nonneg (mul_nonneg (p.d_nonneg (m + 1) (Nat.succ_pos m)) hlast_pos.le) (by norm_num)
    have hnum_pos : 0 < p.k m * (p.u (m + 1) - p.u m) *
        deriv stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a m) :=
      mul_pos (mul_pos (p.k_pos m) (p.u_sub_pos m)) (deriv_stefanF_pos _)
    have hden_pos : 0 < p.a m *
        (upperF p ξStar ⟨m, Nat.lt_succ_self m⟩ - lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩) :=
      mul_pos (p.a_pos m) (upperF_sub_lowerF_pos p hξStar_cone.1 ⟨m, Nat.lt_succ_self m⟩)
    have hfrac_pos : 0 < p.k m * (p.u (m + 1) - p.u m) *
        deriv stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a m) /
        (p.a m * (lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩ -
          upperF p ξStar ⟨m, Nat.lt_succ_self m⟩)) * (-1) := by
      have hrew : p.k m * (p.u (m + 1) - p.u m) *
          deriv stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a m) /
          (p.a m * (lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩ -
            upperF p ξStar ⟨m, Nat.lt_succ_self m⟩)) * (-1) =
          p.k m * (p.u (m + 1) - p.u m) *
          deriv stefanF (ξStar ⟨m, Nat.lt_succ_self m⟩ / p.a m) /
          (p.a m * (upperF p ξStar ⟨m, Nat.lt_succ_self m⟩ -
            lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩)) := by
        have h1 : lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩ -
            upperF p ξStar ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
          intro h; linarith [upperF_sub_lowerF_pos p hξStar_cone.1 ⟨m, Nat.lt_succ_self m⟩]
        have h2 : p.a m ≠ 0 := (p.a_pos m).ne'
        have h3 : upperF p ξStar ⟨m, Nat.lt_succ_self m⟩ -
            lowerF p ξStar ⟨m, Nat.lt_succ_self m⟩ ≠ 0 :=
          (upperF_sub_lowerF_pos p hξStar_cone.1 ⟨m, Nat.lt_succ_self m⟩).ne'
        field_simp [h1, h2, h3]
        ring
      rw [hrew]; exact div_pos hnum_pos hden_pos
    linarith
  let ξInit : Fin m → ℝ := Fin.init ξStar
  have hξInit_cone : ξInit ∈ stefanCone m := by
    refine ⟨fun a b hab ↦ hξStar_cone.1 (Fin.castSucc_lt_castSucc_iff.mpr hab), fun i ↦ ?_⟩
    have hlt : i.castSucc < ⟨m, Nat.lt_succ_self m⟩ := Fin.mk_lt_mk.mpr i.isLt
    have hgt := hξStar_cone.1 hlt
    change 0 < ξStar i.castSucc
    linarith
  have hjump_init : ∀ j : Fin m, dirichletJumpEqs p m (p.u (m + 1)) ξInit j = 0 := by
    intro j
    let j' : Fin (m + 1) := j.castSucc
    have hj'_lt : j'.val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    have hpair : Tendsto (fun k : ℕ ↦ (v (ψ k), dirichletMinimizer p (m + 1) (v (ψ k))))
        atTop (𝓝 (p.u (m + 1), ξStar)) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).prodMk_nhds hψ_lim
    have hcont_at := continuousWithinAt_dirichletJumpEqs_of_lt p (m + 1) j' hj'_lt
      (p.u (m + 1)) hξStar_cone.1
    have hlim_jump : Tendsto (fun k : ℕ ↦
        dirichletJumpEqs p (m + 1) (v (ψ k)) (dirichletMinimizer p (m + 1) (v (ψ k))) j')
        atTop (𝓝 (dirichletJumpEqs p (m + 1) (p.u (m + 1)) ξStar j')) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall fun k ↦
          ⟨Set.mem_univ _, (dirichletMinimizer_mem_stefanCone p (m + 1) (v (ψ k))).1⟩))
    have hjump_j' : dirichletJumpEqs p (m + 1) (p.u (m + 1)) ξStar j' = 0 :=
      tendsto_nhds_unique hlim_jump (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
        (dirichletMinimizer_jumpEqs_zero p (m + 1) (hv_mem (ψ k)).1 j').symm))
    have upperF_init : upperF p ξStar j' = upperF p ξInit j := by
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero =>
        have h1 : (⟨0, hjv⟩ : Fin m).castSucc = ⟨0, Nat.succ_pos m⟩ := rfl
        rw [show j' = (⟨0, hjv⟩ : Fin m).castSucc from rfl, h1, upperF_zero, upperF_zero]
      | succ r =>
        have h1 : (⟨r + 1, hjv⟩ : Fin m).castSucc = ⟨r + 1, Nat.lt_succ_of_lt hjv⟩ := rfl
        rw [show j' = (⟨r + 1, hjv⟩ : Fin m).castSucc from rfl, h1, upperF_succ, upperF_succ]
        simp only [ξInit, Fin.init]; rfl
    have hcoord : ξStar j' = ξInit j := rfl
    rw [← hjump_j', dirichletJumpEqs_def, dirichletJumpEqs_def, upperF_init]
    simp only [j', Fin.val_castSucc, lowerF_eq, hcoord]
    have hj'_ne : j.val + 1 ≠ m + 1 := hj'_lt.ne
    simp only [hj'_ne, ↓reduceIte]
    by_cases hj1 : j.val + 1 < m
    · have hj1_ne : j.val + 1 ≠ m := hj1.ne
      have hcoord_next : ξStar ⟨j.val + 1, hj'_lt⟩ = ξInit ⟨j.val + 1, hj1⟩ := rfl
      simp only [hj1, hj1_ne, Nat.lt_succ_of_lt hj1, ↓reduceDIte, ↓reduceIte, hcoord_next]
    · have hj1_eq : j.val + 1 = m := Nat.le_antisymm j.isLt (Nat.not_lt.mp hj1)
      have hj2 : j.val + 2 = m + 1 := by omega
      simp only [hj1_eq, hj2, lt_irrefl m, Nat.lt_succ_self m, ↓reduceDIte, ↓reduceIte,
        hlast_zero, zero_div, stefanF_zero]
  have hξInit_eq : ξInit = dirichletMinimizer p m (p.u (m + 1)) :=
    (dirichletMinimizer_eq_of_jumpEqs_zero p m (p.u_lt_succ m) hξInit_cone hjump_init).symm
  have hξStar_snoc : ξStar = Fin.snoc (dirichletMinimizer p m (p.u (m + 1))) 0 := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]; exact hlast_zero
    · intro j
      rw [Fin.snoc_castSucc, ← hξInit_eq]
      rfl
  refine ⟨fun k ↦ ψ k + N₀, ?_⟩
  rwa [← hξStar_snoc]

end Papers.arxiv_2608_10732

end
