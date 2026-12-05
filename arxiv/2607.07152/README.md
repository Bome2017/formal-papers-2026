# Formalization of *Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework* (`arXiv:2607.07152v1`)

## Formalization Notes

The notes below record statement and formula discrepancies observed between the compiled source preprint
manuscript.tex (`arXiv:2607.07152v1`) of
Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang, *Link-Based Multimodal Traffic Dynamics Model in
Continuous-Time Framework*, and the machine-checked Lean 4 formulations. Every entry cites exact
compiled line, equation, and algorithm locations in `arXiv:2607.07152v1`, is accompanied by a
compiling Lean counterexample satisfying all standing positivity and conservation assumptions of the
source model, and records the repaired Lean definitions and theorems.

---

### 1. Eq. (2) & Eq. (4) — Redundant Capacity Branch and Loss of Monotonicity in Cumulative Receiving Flow

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Section 2.2.1 Eq. (2)
  (, lines 125–132) and Section 2.2.2 Eq. (4)
  (, lines 160–167).
* **Printed formula**: For $t - L / w^{[m]} \ge 0$, Eq. (2) sets
  $$\overleftarrow{N}^{[m]}(t) = \min\!\left\{N^{[m]}\!\left(L, t - \frac{L}{w^{[m]}}\right) + \rho_j^{[m]} L,\; N^{[m]}\!\left(L, t - \frac{L}{w^{[m]}}\right) + s^{[m]} \frac{L}{w^{[m]}}\right\},$$
  and Eq. (4) retains the same $s^{[m]} L / w^{[m]}$ term alongside $\bar{N}_d^{[m]}(0, t)$, whereas
  for $t - L / w^{[m]} < 0$ both formulas take $\rho_j^{[m]} L$.
* **Note**: In every triangular or trapezoidal fundamental diagram, saturation flow $s^{[m]}$,
  backward shockwave speed $w^{[m]}$, and jam density $\rho_j^{[m]}$ satisfy $s^{[m]} \le w^{[m]} \rho_j^{[m]}$
  (with strict inequality $s^{[m]} < w^{[m]} \rho_j^{[m]}$ whenever the fundamental diagram is triangular,
  since $s^{[m]} = \frac{v^{[m]} w^{[m]}}{v^{[m]} + w^{[m]}} \rho_j^{[m]} < w^{[m]} \rho_j^{[m]}$). Thus
  for $t \ge L / w^{[m]}$ the jam-storage branch is dominated by $N^{[m]}(L, t - L / w^{[m]}) + s^{[m]} L / w^{[m]}$.
  Whenever $s^{[m]} < w^{[m]} \rho_j^{[m]}$ and $N^{[m]}(L, 0) = 0$, $\overleftarrow{N}^{[m]}(t)$ drops
  discontinuously downward from $\rho_j^{[m]} L$ for $t < L / w^{[m]}$ to $s^{[m]} L / w^{[m]} < \rho_j^{[m]} L$
  at $t = L / w^{[m]}$, violating the non-decreasing property of cumulative flows. On the source's own
  Table 1 road parameters ($L = 320$, $v^{[r]} = 14$, $w^{[r]} = 5.6$, $\rho_j^{[r]} = 1/8$, $s^{[r]} = 1/2$)
  and an empty link ($N(0, \cdot) = N(L, \cdot) = 0$), $\overleftarrow{N}^{[r]}(t) = 40$ for
  $t < 400 / 7$, whereas $\overleftarrow{N}^{[r]}(400 / 7) = 200 / 7 < 40$.
* **Compiling counterexamples**: `Papers.arxiv_2607_07152.generalReceivingFlowLiteral_not_mono_of_satFlow_lt` and
  `Papers.arxiv_2607_07152.generalReceivingFlowLiteral_counterexample` in
  [LinkModel.lean](Papers/arxiv_2607_07152/LinkModel.lean).
* **Formalized statement**: Omitting the $s^{[m]} L / w^{[m]}$ term in the $t \ge L / w^{[m]}$ branch gives
  Newell's backward-wave receiving flow `Papers.arxiv_2607_07152.generalReceivingFlow` (Eq. 2) and
  `Papers.arxiv_2607_07152.sharedReceivingFlow` (Eq. 4), which are continuous at $t = L / w^{[m]}$ when $N(L, 0) = 0$
  (`Papers.arxiv_2607_07152.generalReceivingFlow_waveTravelTime_of_outflow_zero`) and unconditionally monotone
  (`Papers.arxiv_2607_07152.generalReceivingFlow_mono`).

---

### 2. Algorithm 1 Steps 2–7 — Supply Division Direction, Demand Pre-Scaling, Single-`j*` Freezing, and Gated `O^{[t]}` Branching

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Section 3.2 (, lines 258, 270) and Algorithm 1 (, Steps 2–5 lines 310–335 and Steps 6–7 lines 336–343; parallel Steps 3–8 in Algorithm 2, lines 416–441).
* **Printed formulas**: Setting $\alpha_{ij} = e_{ij}^{[r]} / \sum_{i' \in I_j} e_{i'j}^{[r]}$, lines 322 and 325–326 compute
  $$\bar{q}_{ij}^{[r]}(t) = \min\!\left\{\alpha_{ij} \overrightarrow{q}_i^{[r]}(t),\; s_{ij}^{[r]}\right\}, \qquad
    q_i^{[r]}(t) = \min\!\left\{\min_{j \in O_i} \frac{\overleftarrow{q}_j^{[r]}(t)}{\alpha_{ij}},\; \sum_{j} \bar{q}_{ij}^{[r]}(t)\right\}, \qquad
    q_{ij}^{[r]}(t) = e_{ij}^{[r]} q_i^{[r]}(t),$$
  while Steps 2–4 gate priority on $a_{j^*} < 1$ for $j^* = \arg\min_{j \in O^{[t]}} a_j^{[r]}(t)$ (assigning $q_{ij}^{[r]} = \min\{e_{ij}\overrightarrow{q}_i^{[r]}(t), s_{ij}^{[r]}\}$ and jumping to Step 6 when $a_{j^*} \ge 1$) and freeze **all** incoming links $i \in I_{j^*}$ in one batch using the full active denominator $\sum_{i' \in A} e_{i'j}^{[r]}$ before looping over $O \setminus O^{[t]}$.
* **Discrepancy (a) — Supply feasibility**: In a merge where $\sum_{i'} e_{i'j}^{[r]} > 1$ (e.g. a two-approach merge $e_{00} = e_{10} = 1$, where $\alpha_{i0} = 1/2$, $\overrightarrow{q}_i^{[r]} = 16$, $s_{i0}^{[r]} = 20$, and $\overleftarrow{q}_0^{[r]} = 10$), dividing $\overleftarrow{q}_0^{[r]}$ by $\alpha_{i0}$ yields $\overleftarrow{q}_0^{[r]} / \alpha_{i0} = 20$, whereas multiplying the supply share $\alpha_{ij} \overleftarrow{q}_j^{[r]}$ by $1 / e_{ij}^{[r]}$ gives $5$. Together with $\sum_j \bar{q}_{ij}^{[r]} = 8$, the printed update assigns $q_i^{[r]} = 8$ and $\sum_i e_{i0} q_i^{[r]} = 16 > 10 = \overleftarrow{q}_0^{[r]}$, exceeding downstream supply. (Line 325 also prints the upper bound index as $j \in I_j$ rather than $j \in O_i$.)
* **Discrepancy (b) — Holding-free principle from pre-scaling**: Pre-scaling $\overrightarrow{q}_i^{[r]}(t)$ by $\alpha_{ij}$ inside $\bar{q}_{ij}^{[r]}$ restricts outgoing link demand even when downstream supply is slack. On a `Fin 2 → Fin 2` intersection (`asymmetricSplitIntersection`) with $\overrightarrow{q}_i^{[r]} = 10$, $s_{ij}^{[r]} = 20$, $e_{00} = 1$, $e_{01} = 0$, $e_{10} = e_{11} = 1/2$, and $(\overleftarrow{q}_0^{[r]}, \overleftarrow{q}_1^{[r]}) = (12, 10)$, the critical reduction index at $j = 0$ is $12 / 15 < 1$, yet pre-scaling caps $\bar{q}_{00}^{[r]} = 20 / 3 < 10$ ($q_0^{[r]} = 20 / 3$, $q_1^{[r]} = 10$) and leaves both downstream supplies strictly unexhausted ($\sum_i q_{i0}^{[r]} = 35 / 3 < 12$ and $\sum_i q_{i1}^{[r]} = 5 < 10$).
* **Discrepancy (c) — Single-`j*` freezing (`argmin a_j`) with unsplit denominators vs. holding-free principle**: Even after replacing $\alpha$-scaling with unscaled demands and Tampère–Jabari capacities $r_j / \sum_{i' \in A} e_{i'j}^{[r]}$, freezing every $i \in I_{j^*}$ in one batch at $j^* = \arg\min_j a_j$ while keeping non-frozen links in the denominator $A$ can violate the holding-free property. On `argminFreezeTrapIntersection` ($\overrightarrow{q} = (10, 2)$, $\overleftarrow{q} = (4, 6)$, $s = 20$, $e_{00} = e_{01} = 1/2$, $e_{10} = 0$, $e_{11} = 1$), the initial active turning sums are $\sum_{i' \in \{0,1\}} e_{i'0} = 1/2$ and $\sum_{i' \in \{0,1\}} e_{i'1} = 3/2$, with reduction indices $a_0 = 4/5 < 6/7 = a_1$. Freezing $I_0 = \{0\}$ at $j^* = \arg\min_j a_j = 0$ evaluates link `0` against the full denominator `Finset.univ`, giving `stepLinkCap` $q_0 = \min(4 / (1/2),\; 6 / (3/2),\; 10) = \min(8, 4, 10) = 4$; the subsequent residual supply $r'_1 = 6 - (1/2) \cdot 4 = 4$ yields $q_1 = \min(4 / 1, 2) = 2$ (and freezing $I_1 = \{0, 1\}$ together in one batch likewise yields $(4, 2)$), leaving $\sum_i e_{i0} q_i = 2 < 4$ and $\sum_i e_{i1} q_i = 4 < 6$. By contrast, simultaneous Tampère–Jabari water-filling freezes `1` first at level `2` and then recomputes link `0` with active denominator $e_{01} = 1/2$ to lift `0` to `8`, saturating $j = 0$.
* **Discrepancy (d) — Gating `O^{[t]}` priority on `a_{j^*} < 1` (lines 312–318) vs. demand invariance and Stage-1 flow preservation**: On a `Fin 2 → Fin 2` intersection (`Otram = {1}`, $e_{00} = 1$, $e_{01} = 0$, $e_{10} = e_{11} = 1/2$, $s = 20$, $\overleftarrow{q} = (3, 5)$) with $\overrightarrow{q} = (4, 8)$, incoming link `1` is strictly supply-constrained under both symmetric and prioritized allocation (`2 < 8` and `6 < 8`), yet $a_1 = \min(1, 5 / 4) = 1$ skips the $O^{[t]}$ priority loop and jumps to Step 6 (`waterFill N = (2, 2)`), whereas raising the already supply-constrained demand $\overrightarrow{q}_1$ from `8` to `12` drops $a_1$ to $5 / 6 < 1$ and activates $O^{[t]}$ priority (`(0, 6)`), violating Demand Invariance; moreover, once Step 4 zeroes $e_{1j}$ after freezing link `1`, returning to Step 2 finds $a_1 = 1$ and line 316 ($\min\{e_{1j}\overrightarrow{q}_1, s_{1j}\} = 0$) overwrites the frozen Stage-1 flows back to `0`.
* **Compiling counterexamples**: `Papers.arxiv_2607_07152.alg1_literal_supply_violation`, `Papers.arxiv_2607_07152.alg1_literal_holding_violation`, `Papers.arxiv_2607_07152.alg1_literal_step2_4_holding_violation`, and `Papers.arxiv_2607_07152.alg1_literal_otram_gate_demand_invariance_violation` in [IntersectionSpillback.lean](Papers/arxiv_2607_07152/IntersectionSpillback.lean).
* **Formalized statement**: `Papers.arxiv_2607_07152.linkDemandCap`, simultaneous Tampère–Jabari `Papers.arxiv_2607_07152.waterFill`, and unconditional two-stage `Papers.arxiv_2607_07152.priorityWaterFill` / `Papers.arxiv_2607_07152.tramPriorityWaterFill` (which runs `waterFill` first on `restrictIncoming N (incomingToOutgoing N Otram)`—excluding non-prioritized links from Stage-1 denominators—and then runs `waterFill` on `residualIntersection`), all proved nonnegative, demand- and saturation-feasible, supply-feasible, holding-free, demand-invariant, and supply-invariant (`Papers.arxiv_2607_07152.waterFill_holding_free`, `Papers.arxiv_2607_07152.waterFill_demand_invariant`, `Papers.arxiv_2607_07152.waterFill_supply_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_holding_free`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_demand_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_supply_invariant`).

---

### 3. Eq. (24) — Turning-Ratio Index in the Denominator of Spillback-Modified Tram Conservation

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Section 3.3, Eq. (24) (, line 388).
* **Printed formula**:
  $$N_j^{[t]}(0, t) = \sum_{i,\, \int_t e_{ij}^{[t]}(t) > 0}
    \frac{\int_t e_{ij}^{[t]}(t) - \tilde{\varepsilon}_j(t) e_{ij}^{[t]}}
         {\int_t \sum_{j'} e_{ij'}^{[t]}(t) - \sum_{j'} \tilde{\varepsilon}_{j'}(t) e_{ij}^{[t]}} N_i^{[t]}(L_i, t).$$
* **Note**: In the second summation in the denominator, $e_{ij}^{[t]}$ carries target index $j$ instead of the summation index $j'$. Consequently, the denominator varies with $j$ rather than representing the total unblocked turning activity out of incoming link $i$, so the resulting coefficients can fail to form a valid stochastic splitting across outgoing links $j$ (they need not sum to $1$ and can fail to satisfy flow conservation). On `[0, 3]` with mutually exclusive binary turns ($e_{00} = \mathbf{1}_{[0, 2]}$, $e_{01} = \mathbf{1}_{(2, 3]}$) and binary spillback indicators ($\tilde{\varepsilon}_0 = 0$, $\tilde{\varepsilon}_1 = 1$), the literal coefficients have strictly positive integrals and strictly positive denominators $1$ and $2$, yet evaluate to $(2 / 1, 0 / 2) = (2, 0)$ with sum $2 \ne 1$.
* **Compiling counterexample**: `Papers.arxiv_2607_07152.tramwaySpillbackRatioLiteral_counterexample` in [IntersectionTramLP.lean](Papers/arxiv_2607_07152/IntersectionTramLP.lean).
* **Formalized statement**: Replacing $e_{ij}^{[t]}$ by $e_{ij'}^{[t]}$ in the denominator sum (integrating the spillback-blocked indicator over the same interval $[0, t]$) yields `Papers.arxiv_2607_07152.tramwaySpillbackRatio`, which is unconditionally nonnegative (`Papers.arxiv_2607_07152.tramwaySpillbackRatio_nonneg`), sums to at most `1` (`Papers.arxiv_2607_07152.sum_tramwaySpillbackRatio_le_one`), and sums to `1` whenever total unblocked turning activity is strictly positive (`Papers.arxiv_2607_07152.sum_tramwaySpillbackRatio_eq_one`), restoring exact intersection flow conservation (`Papers.arxiv_2607_07152.tramwayLP_conservation`).

---

### 4. Algorithm 2 Steps 2–8 — Spillback Sign of Extremum and Buffer Capacity Across Outgoing Links

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Section 3.3, Eq. (21) (, lines 358–362) and Algorithm 2 (, Step 2 line 413 and Steps 3–8 lines 416–441).
* **Printed formulas**: When outgoing link $j$ has active spillback ($\tilde{\varepsilon}_j(t) = 1$), line 413 writes
  $$N_j^{[r]}(0, t) = \max\!\left\{\overleftarrow{N}_j^{[r]}(t),\; \sum_{i \in I_j} e_{ij}^{[r]} N_i^{[r]}(L_i, t)\right\}.$$
  Subsequently, Step 3 (line 417) computes Eq. (21) (with buffer $\tilde{C}$) on $O^{[t]} \cap \tilde{O}$, Step 4 (line 426) adds $\tilde{C}$ to every $\overleftarrow{q}_j^{[r]}(t)$ over $j \in O_i \cap \tilde{O}$, Step 7 (line 436) computes Eq. (16) (without $\tilde{C}$) on $\tilde{O} \setminus (O^{[t]} \cap \tilde{O})$, and Step 8 (line 440) re-invokes Step 4 (which includes $+\tilde{C}$).
* **Discrepancy (a) — Step 2 `max` vs. `min`**: Because the link-receiving bound (§2.1 line 94, Eq. (2)/Eq. (4), parallel to Eq. (19) for tramway supply) requires cumulative inflow into $j$ never to exceed $\overleftarrow{N}_j^{[r]}(t)$, and Eq. (23) / line 449 require nonnegativity of the spillback queue $\sum_{i \in I_j} e_{ij}^{[r]} N_i^{[r]}(L_i, t) - N_j^{[r]}(0, t) \ge 0$ (triggering spillback when $\sum_{i \in I_j} e_{ij}^{[r]} N_i^{[r]}(L_i, t) > N_j^{[r]}(0, t)$), taking $\max$ instead of $\min$ in line 413 violates $N_j^{[r]}(0, t) \le \overleftarrow{N}_j^{[r]}(t)$ whenever $\sum_{i \in I_j} e_{ij}^{[r]} N_i^{[r]}(L_i, t) > \overleftarrow{N}_j^{[r]}(t)$ while also preventing line 449 (`> N_j^{[r]}(0, t)`) from ever triggering (whereas under `min`, line 449 activates precisely when $\sum_{i \in I_j} e_{ij}^{[r]} N_i^{[r]}(L_i, t) > \overleftarrow{N}_j^{[r]}(t)$).
* **Discrepancy (b) — Asymmetric `\tilde{C}` buffer across Steps 4 and 7**: Whereas lines 358–362 augment outgoing supply uniformly by $\tilde{C}$ under spillback, Step 7 triggers the non-tram loop using `reductionIndex` (without $\tilde{C}$) while Step 8 executes Step 4 (with $\tilde{C}$). On `argminFreezeTrapIntersection` with $\tilde{C} = 2$, `reductionIndex N 1 = 6/7 < 1` even though `spillbackReductionIndex N 2 1 = 1` (`Papers.arxiv_2607_07152.alg2_uniform_vs_step7_buffer_mismatch`). (Algorithm 2 also inherits Algorithm 1's Step 2–7 issues, swaps $q_{ij}^{[r]} = \alpha_{ij} q_i^{[r]}$ and $q_{ij}^{[r]} = \min\{\alpha_{ij}\overrightarrow{q}_i^{[r]}, s_{ij}^{[r]}\}$ in lines 423/426, and prints $\sum_j$ for $\sum_i$ in Step 9 line 444.)
* **Compiling counterexamples**: `Papers.arxiv_2607_07152.alg2_line413_max_exceeds_supply` and `Papers.arxiv_2607_07152.alg2_uniform_vs_step7_buffer_mismatch` in [IntersectionSpillback.lean](Papers/arxiv_2607_07152/IntersectionSpillback.lean).
* **Formalized statement**: `Papers.arxiv_2607_07152.spillbackOutflowInflow` replaces `max` with `min` (`Papers.arxiv_2607_07152.spillbackOutflowInflow_le_recv`), and `Papers.arxiv_2607_07152.spillbackActiveIntersection` models the active sub-intersection $(I_{\mathrm{act}}, O_{\mathrm{act}})$ (blocking incoming links turning into or conflicting with spilled-back outgoing links) with uniform buffer `cBuf ≥ 0` on `Oact`, evaluated via both simultaneous `waterFill` and two-stage `tramPriorityWaterFill` on `Otram ∩ spillbackActiveOutgoing ε` (`Papers.arxiv_2607_07152.waterFill_spillbackActive_holding_free`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_spillbackActive_supply_feasible`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_spillbackActive_holding_free`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_spillbackActive_demand_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_spillbackActive_supply_invariant`).

---

### 5. Appendix A, Algorithm 3 Steps 2–3 — Causal Evaluation Times at $(x_A, t_A)$ and $(x_B, t_B)$

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Appendix A, Algorithm 3, Step 2 (line 770) and Step 3 (lines 776–777).
* **Printed formulas**: After computing $(x_A, t_A)$ in Step 2 (lines 768–769) and $(x_B, t_B)$ in Step 3 (lines 774–775), lines 770 and 776 evaluate
  $$N^{[r]}(x_A, t_A) = \min\!\left\{N^{[r]}\!\left(0, t - \frac{x_A}{v^{[r]}}\right),\;
    N^{[r]}(0, t_b) + q_r (t_A - t_b),\;
    N^{[r]}\!\left(L, t - \frac{L - x_A}{w^{[r]}}\right) + \rho_j^{[r]} (L - x_A)\right\},$$
  $$N^{[r]}(x_B, t_B) = \min\!\left\{N^{[r]}\!\left(0, t - \frac{x_B}{v^{[r]}}\right),\;
    N^{[r]}(0, t_b) + q_r (t_B - t_b),\;
    N^{[r]}\!\left(L, t - \frac{L - x_B}{w^{[r]}}\right) + \rho_j^{[r]} (L - x_B)\right\},$$
  and line 777 compares against the same $t - (L - x_B)/w^{[r]}$ boundary term (lines 776–777 also omit closing parentheses before $+\,\rho_j^{[r]}(L - x_B)$).
* **Note**: In both steps, the Lax–Hopf upstream and downstream characteristic origin times arriving at $(x_A, t_A)$ and $(x_B, t_B)$ use $t$ instead of $t_A$ and $t_B$ respectively (contrast Algorithm 4 line 809, which uses $t_D - x_D / v^{[t]}$ and $t_D - (L - x_D) / w^{[t]}$). In Step 2, whenever $x_A > L / 2$ inside the active window $t - L / w^{[r]} - L / v^{[t]} < t_b < t$, we have $t - (L - x_A) / w^{[r]} > t_A$ (`Papers.arxiv_2607_07152.alg3Line770_evalTime_gt_tA_iff`), evaluating boundary outflows strictly in the future of $t_A$; on Table 1 parameters ($L = 320$, $v^{[t]} = 8$, $v^{[r]} = 14$, $w^{[r]} = 5.6$) with $t = 60, t_b = 0$, both $t - x_A/v^{[r]}$ and $t - (L - x_A)/w^{[r]}$ exceed $t_A$. Similarly, in Step 3 under $0 < v^{[t]} < v^{[r]}$, $t - x_B / v^{[r]} > t_B$ holds iff $x_B < L / 2$ (`Papers.arxiv_2607_07152.alg3Line776_evalTime_gt_tB_iff`), and on Table 1 speeds with $t = 40, t_b = 10$ the repaired point satisfies $0 < x_B < L / 2$ and $t_B < t - x_B / v^{[r]}$ (`Papers.arxiv_2607_07152.alg3Line776_future_time_counterexample`).
* **Compiling counterexamples**: `Papers.arxiv_2607_07152.alg3Line770_evalTime_gt_tA_iff`, `Papers.arxiv_2607_07152.alg3Line770_future_time_counterexample`, `Papers.arxiv_2607_07152.alg3Line776_evalTime_gt_tB_iff`, and `Papers.arxiv_2607_07152.alg3Line776_future_time_counterexample` in [InternalBoundary.lean](Papers/arxiv_2607_07152/InternalBoundary.lean).
* **Formalized statement**: `Papers.arxiv_2607_07152.alg3RoadDownstreamInternal` evaluates the characteristics from $t_A$ (`pA.2 - pA.1 / Fr.freeFlowSpeed` and `pA.2 - (G.length - pA.1) / Fr.waveSpeed`), and `Papers.arxiv_2607_07152.alg3RoadUpstreamInternal` evaluates the characteristics from $t_B$ (`pB.2 - pB.1 / Fr.freeFlowSpeed` and `pB.2 - (G.length - pB.1) / Fr.waveSpeed`).

---

### 6. Appendix A, Algorithm 3 Step 3 — Missing Link-Length Offset in Upstream Point $(x_B, t_B)$

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Appendix A, Algorithm 3, Step 3, lines 774–775.
* **Printed formulas**: Within the active window $t - L / v^{[t]} \le t_b < t - L / v^{[r]}$, lines 774–775
  write
  $$x_B = v^{[t]} v^{[r]} \frac{t - t_b}{v^{[r]} - v^{[t]}}, \qquad
    t_B = \frac{v^{[t]} t_b - v^{[r]} t}{v^{[t]} - v^{[r]}}.$$
* **Note**: These formulas solve $x_B = v^{[t]}(t_B - t_b)$ together with $x_B = v^{[r]}(t_B - t)$
  (a characteristic through $(0, t)$) rather than $L - x_B = v^{[r]}(t - t_B)$ (the forward road
  characteristic arriving at $(L, t)$). Consequently $t_B > t$ holds for every $0 < v^{[t]} < v^{[r]}$ and
  $t_b < t$ (`Papers.arxiv_2607_07152.alg3PointBLiteral_snd_gt_of_lt`), and on Table 1 parameters ($L = 320$,
  $v^{[t]} = 8$, $v^{[r]} = 14$, $t = 40$, $t_b = 5$) the printed formulas give $x_B = 1960/3 > 320$ and
  $t_B = 260/3 > 40$.
* **Compiling counterexamples**: `Papers.arxiv_2607_07152.alg3PointBLiteral_snd_gt_of_lt` and
  `Papers.arxiv_2607_07152.alg3PointBLiteral_counterexample` in [InternalBoundary.lean](Papers/arxiv_2607_07152/InternalBoundary.lean).
* **Formalized statement**: `Papers.arxiv_2607_07152.alg3PointB` adds the missing $-v^{[t]} L$ and $-L$ terms,
  defining
  $$x_B = \frac{v^{[t]} v^{[r]} (t - t_b) - v^{[t]} L}{v^{[r]} - v^{[t]}}, \qquad
    t_B = \frac{v^{[r]} t - v^{[t]} t_b - L}{v^{[r]} - v^{[t]}},$$
  which uniquely satisfies $x_B = v^{[t]}(t_B - t_b)$ and $L - x_B = v^{[r]}(t - t_B)$
  (`Papers.arxiv_2607_07152.eq_alg3PointB_iff`) inside $(0, L] \times (t_b, t]$ (`Papers.arxiv_2607_07152.alg3PointB_bounds`) and is
  used in `Papers.arxiv_2607_07152.alg3RoadUpstreamInternal`. (Notice also that Algorithm 4's $x_D$ formula in line 806
  includes the corresponding $v^{[r]} L$ term.)

---

### 7. Appendix B, Eq. (29) — Reversed Inequality Sign for Non-Tight Outgoing Links

* **Source location**: `manuscript.tex` (`arXiv:2607.07152v1`), Appendix B, Eq. (29),
  lines 831–833.
* **Printed formula**: For outgoing links $j$ of a supply-constrained incoming link $i$ whose supply
  constraints are *not* attained, Eq. (29) writes
  $$\frac{\overleftarrow{q}_j^{[r]}(t)}{\alpha_{ij}} < \min_{e_{ij'}^{[r]} > 0}\!\left\{\frac{\overleftarrow{q}_{j'}^{[r]}(t)}{\alpha_{ij'}}\right\}, \qquad \overleftarrow{q}_j^{[r]}(t) > 0,\; e_{ij}^{[r]} > 0.$$
* **Note**: By definition of minimum over $e_{ij'}^{[r]} > 0$, no element $j$ with $e_{ij}^{[r]} > 0$
  can have $\overleftarrow{q}_j^{[r]}(t) / \alpha_{ij}$ strictly less than the minimum, so the condition
  defines the empty set, while Eq. (30) immediately afterward uses the reverse bound
  $\overleftarrow{q}_j^{[r]}(t) / \alpha_{ij} > \min_{e_{ij'}^{[r]} > 0} \{\overleftarrow{q}_{j'}^{[r]}(t) / \alpha_{ij'}\}$
  to deduce positive residual supply.
* **Compiling counterexample**: `Papers.arxiv_2607_07152.appendixB_line832_empty` in
  [IntersectionSpillback.lean](Papers/arxiv_2607_07152/IntersectionSpillback.lean), demonstrating on a strictly positive symmetric
  `Fin 2 → Fin 2` intersection (`turn = 1/2`, `qSend = 10`, `qRecv = (4, 8)`, `sat = 20`) that the `<`
  set is empty whereas the `>` set is nonempty and selects the non-bottleneck outgoing link `1`.
* **Amended proof**: Replacing `<` with `>` matches both Eq. (30) and the full iterative invariance and
  holding-free proof formalized in `Papers.arxiv_2607_07152.waterFill_holding_free`,
  `Papers.arxiv_2607_07152.waterFill_demand_invariant`, and `Papers.arxiv_2607_07152.waterFill_supply_invariant`.

## Source & Attribution

- **Title**: *Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework*
- **Author(s)**: Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang
- **Copyright**: Copyright © 2026 Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2607.07152 (`arXiv:2607.07152`, staged source `manuscript.tex`, recorded as `arXiv:2607.07152v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_07152.lean` and `Papers/arxiv_2607_07152/*.lean`) and companion documentation (`README.md`) constitute an AI-generated mathematical formalization adapted from the source preprint, translating its mathematical definitions, algorithmic operators, theorems, and one-node benchmark instantiations into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the continuous-time Multimodal Link Transmission Model (M-LTM) of Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang (`arXiv:2607.07152v1`, `manuscript.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms beyond standard Lean axioms, and no unproven hypothesis callbacks. All declarations across every submodule live strictly inside `namespace Papers.arxiv_2607_07152`:

1. **Dedicated-ROW Multimodal Link Model & Fundamental Diagrams (Section 2.2.1, `LinkModel.lean`)**: Mode-indexed triangular/trapezoidal fundamental diagrams (`Papers.arxiv_2607_07152.TriangularFD`, `Papers.arxiv_2607_07152.TriangularFD.ofTriangular`), congested-branch density inversion (`Papers.arxiv_2607_07152.TriangularFD.isGreatest_preimage_flux_congestedDensity`), cumulative boundary curves with strict-past suprema and discrete arrivals (`Papers.arxiv_2607_07152.LinkCurves`, `Papers.arxiv_2607_07152.LinkCurves.pastInflowSup`, `Papers.arxiv_2607_07152.LinkCurves.pastOutflowSup`, `Papers.arxiv_2607_07152.LinkCurves.singleArrival`), and dedicated right-of-way cumulative sending/receiving flows (`Papers.arxiv_2607_07152.generalSendingFlow`, repaired `Papers.arxiv_2607_07152.generalReceivingFlow` with unconditional monotonicity `Papers.arxiv_2607_07152.generalReceivingFlow_mono`).
2. **Shared-ROW Link Flows & Moving-Bottleneck Internal Boundaries (Section 2.2.2 & Appendix A, `InternalBoundary.lean`)**: Shared-ROW internal boundary operators valued in `WithTop ℝ` (`Papers.arxiv_2607_07152.sharedSendingFlow`, `Papers.arxiv_2607_07152.sharedReceivingFlow`) and the exact space-time characteristic intersections and end-to-end internal boundary operators of Algorithms 3–4 (`Papers.arxiv_2607_07152.alg3PointA`, repaired `Papers.arxiv_2607_07152.alg3PointB`, `Papers.arxiv_2607_07152.alg4PointD`, `Papers.arxiv_2607_07152.alg3RoadDownstreamInternal`, `Papers.arxiv_2607_07152.alg3RoadUpstreamInternal`, `Papers.arxiv_2607_07152.alg4TramUpstreamInternal`, `Papers.arxiv_2607_07152.alg4TramDownstreamInternal`, and benchmark activations `Papers.arxiv_2607_07152.benchmarkLinkGeometry_alg3_internal_active`, `Papers.arxiv_2607_07152.benchmarkLinkGeometry_alg4_internal_active`).
3. **Unprotected Tram Stop Node Model & FIFO Dwell Blockage (Section 3.1, `TramStop.lean`)**: Virtual stop parameters (`Papers.arxiv_2607_07152.TramStop`), scheduled tram events (`Papers.arxiv_2607_07152.ScheduledTram`), order-independent FIFO dwelling/waiting updates (`Papers.arxiv_2607_07152.IsFIFODwell`, `Papers.arxiv_2607_07152.dwellUpdate`, `Papers.arxiv_2607_07152.tramDepartureDwell`, `Papers.arxiv_2607_07152.roadWaitingTime`, permutation invariance, and FIFO preservation), stop sending/receiving flows and link-node boundary transfers (`Papers.arxiv_2607_07152.tramStopSendingFlow`, `Papers.arxiv_2607_07152.tramStopReceivingFlow`, `Papers.arxiv_2607_07152.stopTramInLinkOutflow`, `Papers.arxiv_2607_07152.stopTramOutLinkInflow`, `Papers.arxiv_2607_07152.stopRoadTransfer`), dwelling-induced road traffic freezing (`Papers.arxiv_2607_07152.stopRoadTransfer_le_preDwell`, `Papers.arxiv_2607_07152.stopRoadTransfer_frozen_during_dwell`), and berth capacity / headway bounds.
4. **Signalized Intersection Road Water-Filling, Tram Priority, Spillback, & IHF Proof (Sections 3.2–3.3 & Appendix B, `IntersectionModel.lean`, `IntersectionWaterFill.lean`, `IntersectionSpillback.lean`)**: Cumulative-flow derivatives (`Papers.arxiv_2607_07152.demandFlowRate`, `Papers.arxiv_2607_07152.supplyFlowRate`), finite-graph intersection carrier (`Papers.arxiv_2607_07152.RoadIntersection`), `sInf`-defined demand-saturation cap (`Papers.arxiv_2607_07152.linkDemandCap`, `Papers.arxiv_2607_07152.le_linkDemandCap_iff`), reduction indices without and with intersection buffer supply (`Papers.arxiv_2607_07152.reductionIndex`, `Papers.arxiv_2607_07152.spillbackReductionIndex`), spillback queue indicators and demand rates (`Papers.arxiv_2607_07152.spillbackIndicator`, `Papers.arxiv_2607_07152.spillbackDemandRate`), and both single-stage (`Papers.arxiv_2607_07152.waterFill`, `Papers.arxiv_2607_07152.waterFillFlow`) and unconditional two-stage tram-priority (`Papers.arxiv_2607_07152.priorityWaterFill`, `Papers.arxiv_2607_07152.tramPriorityWaterFill`, `Papers.arxiv_2607_07152.tramPriorityWaterFillFlow`) Tampère–Jabari iterative water-filling allocations proved nonnegative, demand/saturation/supply-feasible, holding-free (`Papers.arxiv_2607_07152.waterFill_holding_free`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_holding_free`), demand-invariant (`Papers.arxiv_2607_07152.waterFill_demand_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_demand_invariant`), and supply-invariant (`Papers.arxiv_2607_07152.waterFill_supply_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_supply_invariant`), together with Step 8 cumulative flow integrals (`Papers.arxiv_2607_07152.cumulativeRoadOutflow`, `Papers.arxiv_2607_07152.cumulativeRoadInflow`, `Papers.arxiv_2607_07152.cumulativeRoad_conservation`, `Papers.arxiv_2607_07152.tramPriorityCumulativeOutflow`, `Papers.arxiv_2607_07152.tramPriorityCumulativeInflow`, `Papers.arxiv_2607_07152.tramPriorityCumulative_conservation`) and the spillback-restricted active sub-intersection (`Papers.arxiv_2607_07152.spillbackActiveIncoming`, `Papers.arxiv_2607_07152.spillbackActiveIntersection`, blocking incoming links turning into or conflicting with spilled-back outgoing links and applying buffer `cBuf` uniformly across `Oact` under both `waterFill` and `tramPriorityWaterFill`).
5. **Tramway Intersection Linear Program & Spillback Conservation (Sections 3.2–3.3, `IntersectionTramLP.lean`)**: Time-integrated tramway turning proportions (`Papers.arxiv_2607_07152.tramwayIntegratedRatio`) and repaired spillback-modified ratios (`Papers.arxiv_2607_07152.tramwaySpillbackRatio`) proved nonnegative and summing to `1` under positive unblocked activity; canonical linear program polytope (`Papers.arxiv_2607_07152.TramwayLP`, `Papers.arxiv_2607_07152.tramwayLPFeasible`) proved nonempty, convex, closed, and compact, attaining simultaneous Pareto maxima across cumulative outflows, inflows, and their sum (`Papers.arxiv_2607_07152.exists_isMaxOn_tramwayLP_pareto`), plus closed-form single-bottleneck and `2 × 2` merging/diverging solutions.
6. **Validation Metrics, Table 1 Parameters, & One-Node Case Studies (Section 4.1, `ValidationMetrics.lean`, `TableOneStopBenchmark.lean`, `IntersectionBenchmarks.lean`)**: The GEH statistic (`Papers.arxiv_2607_07152.gehStatistic`, including exact `GEH < 4` and `GEH < 5` algebraic characterizations) and normalized $L^2$ deviation (`Papers.arxiv_2607_07152.normalizedDeviation`, including scale invariance, uniform bounds, and continuous/a.e. zero characterizations), Table 1 SI parameter identities (`Papers.arxiv_2607_07152.tableOneTwoLaneRoadFD`, `Papers.arxiv_2607_07152.tableOneDemandRate`, `Papers.arxiv_2607_07152.tableOneCumulativeDemand`), and complete formal instantiations of the Section 4.1 tram-stop disturbance (`50` s FIFO extension, road blockage, 1- vs 2-berth comparison) and 4-way signalized intersection benchmarks (`Papers.arxiv_2607_07152.sec412BottleneckLP`, `Papers.arxiv_2607_07152.sec412RoadIntersection`, `Papers.arxiv_2607_07152.sec412RoadIntersection_waterFill_analysis`, `Papers.arxiv_2607_07152.sec412RoadIntersection_tramPriority_dissipation` across unsaturated, peak, demand-invariant, high-demand, `2400`–`2600` s tram-priority queue dissipation, post-`2400` s recovery, and spillback-active regimes, plus the two-line integrated tram LP `Papers.arxiv_2607_07152.sec412TramwayLP`), together with a piecewise-continuous acceptance witness (`GEH < 4`, `D < 1%`).

**Out of scope and modeling scope:** Empirical microscopic SUMO simulations, figures, and large-scale numerical experiments reported in Section 4 (including the arterial network simulations in Section 4.2 and the empirical Dresden VAMOS network validation and P+R / speed-limit control evaluations in Section 4.3, along with numerical tables comparing externally executed simulation outputs) lie outside the scope of this formalization. In Sections 3.2–3.3, `Papers.arxiv_2607_07152.waterFill`, `Papers.arxiv_2607_07152.tramPriorityWaterFill`, and `Papers.arxiv_2607_07152.spillbackActiveIntersection` formalize simultaneous Tampère–Jabari water-filling within each priority stage and uniform buffer `cBuf` across `Oact` rather than literal `α`-pre-scaling, single-`j*` freezing, gated `a_{j*} < 1` priority branching, or asymmetric Step 4/7 `\tilde{C}`. Seven grouped formula and algorithmic discrepancies across `arXiv:2607.07152v1` (with compiling Lean counterexamples satisfying all standing positivity and conservation assumptions) are documented alongside their amended formulations in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Location (`manuscript.tex`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_07152/LinkModel.lean` | §2.2.1 (, Eqs. 1–2), §4.1 Table 1, App. A | `Papers.arxiv_2607_07152.TriangularFD`, `Papers.arxiv_2607_07152.LinkGeometry`, `Papers.arxiv_2607_07152.LinkCurves`, `Papers.arxiv_2607_07152.generalSendingFlow`, `Papers.arxiv_2607_07152.generalReceivingFlow`, `Papers.arxiv_2607_07152.generalReceivingFlowLiteral_counterexample` |
| `Papers/arxiv_2607_07152/InternalBoundary.lean` | §2.2.2 (, Eqs. 3–4), App. A Algs. 3–4 | `Papers.arxiv_2607_07152.sharedSendingFlow`, `Papers.arxiv_2607_07152.sharedReceivingFlow`, `Papers.arxiv_2607_07152.alg3PointA`, `Papers.arxiv_2607_07152.alg3PointB`, `Papers.arxiv_2607_07152.alg4PointD`, `Papers.arxiv_2607_07152.alg3RoadDownstreamInternal`, `Papers.arxiv_2607_07152.alg3RoadUpstreamInternal`, `Papers.arxiv_2607_07152.alg4TramUpstreamInternal`, `Papers.arxiv_2607_07152.alg4TramDownstreamInternal`, `Papers.arxiv_2607_07152.alg3Line770_future_time_counterexample`, `Papers.arxiv_2607_07152.alg3Line776_future_time_counterexample` |
| `Papers/arxiv_2607_07152/TramStop.lean` | §3.1 (, Eqs. 5–13), §4.1 Table 1 & stop params | `Papers.arxiv_2607_07152.TramStop`, `Papers.arxiv_2607_07152.ScheduledTram`, `Papers.arxiv_2607_07152.IsFIFODwell`, `Papers.arxiv_2607_07152.dwellUpdate`, `Papers.arxiv_2607_07152.tramDepartureDwell`, `Papers.arxiv_2607_07152.roadWaitingTime`, `Papers.arxiv_2607_07152.tramStopSendingFlow`, `Papers.arxiv_2607_07152.tramStopReceivingFlow`, `Papers.arxiv_2607_07152.stopTramInLinkOutflow`, `Papers.arxiv_2607_07152.stopTramOutLinkInflow`, `Papers.arxiv_2607_07152.stopRoadTransfer`, `Papers.arxiv_2607_07152.stopRoadTransfer_frozen_during_dwell` |
| `Papers/arxiv_2607_07152/IntersectionModel.lean` | §3.2–3.3 (Eqs. 14–16, 21–23) | `Papers.arxiv_2607_07152.demandFlowRate`, `Papers.arxiv_2607_07152.supplyFlowRate`, `Papers.arxiv_2607_07152.RoadIntersection`, `Papers.arxiv_2607_07152.linkDemandCap`, `Papers.arxiv_2607_07152.reductionIndex`, `Papers.arxiv_2607_07152.spillbackReductionIndex`, `Papers.arxiv_2607_07152.spillbackIndicator`, `Papers.arxiv_2607_07152.spillbackDemandRate` |
| `Papers/arxiv_2607_07152/IntersectionWaterFill.lean` | §3.2 Alg. 1, App. B (, Eqs. 27–33) | `Papers.arxiv_2607_07152.waterFill`, `Papers.arxiv_2607_07152.waterFill_holding_free`, `Papers.arxiv_2607_07152.priorityWaterFill`, `Papers.arxiv_2607_07152.tramPriorityWaterFill`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_holding_free`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_demand_invariant`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_supply_invariant`, `Papers.arxiv_2607_07152.cumulativeRoadOutflow`, `Papers.arxiv_2607_07152.tramPriorityCumulativeOutflow` |
| `Papers/arxiv_2607_07152/IntersectionSpillback.lean` | §3.3 Alg. 2, literal Alg. 1–2 / App. B witnesses | `Papers.arxiv_2607_07152.spillbackActiveIncoming`, `Papers.arxiv_2607_07152.spillbackActiveIntersection`, `Papers.arxiv_2607_07152.tramPriorityWaterFill_spillbackActive_holding_free`, `Papers.arxiv_2607_07152.spillbackOutflowInflow`, `Papers.arxiv_2607_07152.alg1_literal_step2_4_holding_violation`, `Papers.arxiv_2607_07152.alg1_literal_otram_gate_demand_invariance_violation`, `Papers.arxiv_2607_07152.alg2_uniform_vs_step7_buffer_mismatch` |
| `Papers/arxiv_2607_07152/IntersectionTramLP.lean` | §3.2–3.3 (Eqs. 17–20, 24) | `Papers.arxiv_2607_07152.tramwayIntegratedRatio`, `Papers.arxiv_2607_07152.tramwaySpillbackRatio`, `Papers.arxiv_2607_07152.TramwayLP`, `Papers.arxiv_2607_07152.tramwayInflow`, `Papers.arxiv_2607_07152.tramwayLPFeasible`, `Papers.arxiv_2607_07152.exists_isMaxOn_tramwayLP_pareto`, `Papers.arxiv_2607_07152.tramwayLP_conservation`, `Papers.arxiv_2607_07152.tramwayLP_single_bottleneck`, `Papers.arxiv_2607_07152.tramwayLP_two_by_two_unique_max` |
| `Papers/arxiv_2607_07152/ValidationMetrics.lean` | §4 (, Eqs. 25–26) | `Papers.arxiv_2607_07152.gehStatistic`, `Papers.arxiv_2607_07152.normalizedDeviation` |
| `Papers/arxiv_2607_07152/TableOneStopBenchmark.lean` | §4.1 (, Table 1 ), §4.1.1 | `Papers.arxiv_2607_07152.tableOneTwoLaneRoadFD`, `Papers.arxiv_2607_07152.tableOneDemandRate`, `Papers.arxiv_2607_07152.tableOneCumulativeDemand`, `Papers.arxiv_2607_07152.sec411TramSchedule_extra_waiting`, `Papers.arxiv_2607_07152.sec411TramSchedule_overlap_blockage` |
| `Papers/arxiv_2607_07152/IntersectionBenchmarks.lean` | §4.1.2, §4 metric witness | `Papers.arxiv_2607_07152.sec412BottleneckLP_peak_infeasible`, `Papers.arxiv_2607_07152.sec412RoadIntersection`, `Papers.arxiv_2607_07152.sec412RoadIntersection_waterFill_analysis`, `Papers.arxiv_2607_07152.sec412RoadIntersection_tramPriority_dissipation`, `Papers.arxiv_2607_07152.sec412TramwayLP_merging_east`, `Papers.arxiv_2607_07152.shiftedPiecewise_benchmark_acceptance` |
| `Papers/arxiv_2607_07152.lean` | Paper umbrella re-exporting all modules | Re-exports all 10 submodules above |
