# Registro de cambios de enunciados

Todo cambio en `snapshot/statements.txt` (enunciados congelados, verificación V1) se registra aquí con su motivo.

| Fecha | Declaración | Cambio | Motivo | Hallado por |
|---|---|---|---|---|
| 2026-12-02 | `run_smul`, `states_smul`, `decided_smul` | la hipótesis de equivariancia `hf` se exige sólo en las capas que no son entrada | las funciones de las capas de entrada nunca se usan; con la hipótesis anterior el teorema no se aplicaba ni a la cadena `0 → 1` con la acción de `Equiv.Perm Bool`. El teorema queda **más fuerte** | V7 (testigo de no vacuidad) |
| 2026-12-02 | activitySheaf_restrict → `activitySheafRestrict` | renombre | convención de Mathlib: definiciones en `lowerCamelCase` | V4 (`#lint`, `defsWithUnderscore`) |
| 2026-12-02 | classical_shadow → `classicalShadow` | renombre | ídem | V4 |
| 2026-12-02 | `ψ` | cambia el hash del cuerpo | usa `activitySheafRestrict` (renombre) | V1 |
| 2026-12-02 | `Loc.eq_below` | **nuevo** | B3: la inducción "debajo de una capa", antes duplicada en `Loc.ext_layer` y `Loc.ext_tang`, ahora es un lema; los enunciados de ambos no cambian | V1 |
| 2026-12-02 | `ofEdges`, `le_lpt_cases`, `eq_of_le_lpt` | **nuevos** | B1/B2: constructor de redes desde la lista de aristas (acíclica por construcción); lemas genéricos de "qué hay debajo de una capa" | V1 |
| 2026-12-02 | `res`, `XorNet.xn`, `TipNet.tn` | cambia el cuerpo, no las aristas | ahora `ofEdges n [aristas]`; mismas listas de aristas (cotejado también por el oráculo V8) | V1 |
| 2026-12-02 | resAdj, XorNet.adj, TipNet.adj (y sus instancias `DecidableRel`), XorNet.sink, TipNet.sink | **eliminados** | sustituidos por `ofEdges` y `eq_of_le_lpt`; ningún teorema los usaba fuera de los ejemplos | V1 |
| 2026-12-02 | `Graded.truth_mem`, `Graded.truth_eq_one_iff`, `Γ.truth_monotone`, `Γ.truth_eq_one_iff` | **más fuertes**: se quita `0 < mass μ` | R4: la hipótesis sobraba (con masa 0 la verdad graduada vale 1 y el defecto 0); V5 no la ve porque no es deducible sino innecesaria | V1 |
| 2026-12-02 | Γ.L → `Γ.layerFDeriv`, Γ.pt → `Γ.workingPoint`, Γ.e → `Γ.edge`, pt_le_tang/pt_le_pred → `lpt_le_tang`/`lpt_le_pred` | **renombres** (B7) | nombres de una letra o que no coincidían con `lpt`; `Dw`, `Dx` sólo cambian de cuerpo por el renombre (notación del artículo, se conservan) | V1 |
| 2026-12-02 | ψ, ψ_res, ψ_injective, ψ_surjective → `sheafVal…`; TipNet.fam, fam_two, fam_zero → `tipFamily…`; s₂, s₀ → `tipTwoPass`, `tipZeroPass`; TipNet.h₂, h₀ → `two_le_tang`, `zero_le_tang`; c2, c3 → `conv_two`, `conv_three` | **renombres** (B7) | nombres griegos, de una letra o con forma de hipótesis; `A₃`, `S₃`, `tang_not_limit` y los teoremas de `XorNet` sólo cambian por el nombre citado | V1 |
| 2026-12-02 | `XorNet.decided_tang` | mismo enunciado, prueba nueva | es `decided_mono` aplicado a `decided_data` (antes reprobaba lo mismo) | V1 |
| 2026-12-02 | `Γ.val_run_eq`, `QLL.approx_step` | **nuevos** | R4: `val_run_eq` (el run es la única familia con las ecuaciones y las entradas de `ω`) sustituye la construcción repetida en `run_eq_fwd` y `run_smul`; `approx_step` es el paso binario común a `∧` y `∨` en `approx` | V1 |
| 2026-12-02 | `Γ.decided_iff_separates` | se mueve de `Learning` a `Logic` | mismo enunciado; es un lema de lógica (en `Learning` necesitaba `omit [Fintype Ω]`) | V1 |
| 2026-12-02 | `XorNet.decided_tang` | **más fuerte**: toda proposición `Q`, no sólo `P`; prueba nueva (la sonda 1) | la tang de `xn` decide todo porque sus puntas son las dos entradas; el enunciado anterior ocultaba que es trivial (H-02) | auditoría final |
| 2026-12-02 | `XorNet.merge_destroys_information` (antes information_lost_and_recovered) | **renombre**; cláusula nueva `lpt 2 ≤ tang`; la tang va antes que la fusión | el relato "decidido, perdido y recuperado por pegado" era falso: la tang está arriba de la fusión (H-02) | auditoría final |
| 2026-12-02 | `XorNet.excluded_middle_fails`, `XorNet.synergy` | mismo enunciado, prueba nueva | el primero es una instancia de `DoubleNeg.notMem_sup_compl` (H-03); la tercera parte del segundo es `decided_tang Q` | auditoría final |
| 2026-12-02 | `DoubleNeg.mem_sup_compl_iff`, `DoubleNeg.notMem_sup_compl`, `DoubleNeg.notMem_sup_compl_Iic` | **nuevos** | el tercero excluido falla en todo poset con dos puntos comparables, sin datos (H-03, la sonda 3) | auditoría final |
| 2026-12-02 | `Graded.neg_step_iff` (antes Graded.lemma_3_2_iff), `decided_iff_neg_step` (antes decided_iff_lemma_3_2) | **renombres**, mismo enunciado | formalizan el paso de negación `π★¬P = ¬π★P` de la prueba del Lema 3.2 de BB (p. 52), no el lema (H-16) | auditoría final |
