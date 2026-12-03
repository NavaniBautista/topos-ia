# Bitácora de la revisión línea por línea (R4 de `PLAN_REVISION.md`)

Jorge Navani Bautista Serrano. 2 de diciembre de 2026.

Cada módulo se leyó completo, en el orden de dependencias de la Parte III, con la checklist
(enunciado, prueba, nombre y docstring, dependencias, fuente). Cada cambio pasó por `scripts/verify.sh`
(build con linters de Mathlib como errores, `leanchecker` por módulo, V1 enunciados congelados, V4
`#lint`, V7 testigos, V8 oráculo en Python) antes de su commit. Los cambios de enunciado están en
`CAMBIOS_DE_ENUNCIADOS.md`.

Commits: `319cfe4` (1/3), `0b869e8` B9 (2/3), `f936d48` y `101faad` (3/3).

## Hallazgos por módulo

| Módulo | Enunciados | Pruebas | Nombres / docstrings / imports |
|---|---|---|---|
| `Site` | ✓ | ✓ | `c3` → `conv_three` |
| `Errata` | ✓ | ✓ | `e` → `edge` |
| `Generation` | ✓ (`mem_gen_iff` necesita su binder explícito: la variable sólo aparece en la prueba) | ✓ | cita en bloque del docstring reparada |
| `NetGeneration` | ✓ | casos `orig`/`tang` idénticos fusionados en `J0_stable`, `J0_le_J`, `J_eq_gen` | ✓ |
| `Backprop` | ✓ | `lemma_1_1`: reindexado con `Equiv.sum_comp` (−6 líneas) | `L` → `layerFDeriv`, `pt` → `workingPoint`; `Dw`, `Dx` se conservan (notación del artículo) |
| `Functioning` | ✓ | ✓ | `pt_le_*` → `lpt_le_*` |
| `Data` | ✓ | nuevo `val_run_eq` (el run es la única familia con ecuaciones + entradas) | ✓ |
| `Graded` | **`truth_mem` y `truth_eq_one_iff` más fuertes** (sin `0 < mass`) | ✓ | docstring de `truth_mem` |
| `DoubleNeg` | ✓ | `regularEquiv.map_rel_iff'` más corto | ✓ |
| `Logic` | **`truth_monotone`, `truth_eq_one_iff` más fuertes** | ✓ | recibe `decided_iff_separates` (antes en `Learning`, con `omit`) |
| `Internal` | ✓ | `forces_not_mixed_iff` usaba una copia de `DoubleNeg.exists_isMin_le` | ✓ |
| `Entropy` | ✓ | ✓ | `omit` mínimos (ver B8) |
| `Conditioning` | ✓ | ✓ | imports `RingTheory.Etale/Flat/TotallySplit` (restos de `#min_imports`) → Mathlib.Analysis.Convex.Jensen |
| `VigneauxSite` | ✓ | ✓ | `omit [Fintype Ω]` + mismo binder en `isLaw_cond`; 4 `Classical` innecesarios |
| `Information` | ✓ | ✓ | ✓ |
| `Gluing` | ✓ | `run_eq_fwd` vía `val_run_eq` (−12 líneas) | ✓ |
| `Star` | ✓ | ✓ | `ψ` → `sheafVal`, `fam` → `tipFamily` |
| `Bridge` | ✓ | `decided_iff_le_label` 15 → 6 líneas | docstring añadido |
| `Invariance` | ✓ | ✓ | ✓ |
| `Symmetry` | ✓ | `run_smul` vía `val_run_eq` (−14 líneas) | ✓ |
| `QLL` | ✓ | `approx`: paso binario común `approx_step` (31 → 13 líneas) | ✓ |
| `Learning` | ✓ | `softAtoms_hard`: ramas idénticas fusionadas | 3 `Classical` innecesarios |
| `Trainable` | ✓ | ✓ | ✓ |
| `Examples` | ✓ | `decided_tang` = `decided_mono` ∘ `decided_data` | `c2`, `c3`, `s₂`, `s₀`, `h₂`, `h₀` → `conv_two`, `conv_three`, `tipTwoPass`, `tipZeroPass`, `two_le_tang`, `zero_le_tang`; un solo `namespace Γ` |
| `Main` | ✓ (cada cláusula de `topos_ia` es un teorema citado) | ✓ | ✓ |

## Tareas B

* **B5** (R3) golf automático: 2 pruebas aceptadas.
* **B6** pruebas largas: `lemma_1_1` (53 → 47), `approx` (31 → 13), `decided_iff_le_label`, `run_smul`,
  `run_eq_fwd`. Quedan largas por razones de fondo: `tang_to_star_not_surjective` y `tipFamily`
  (casos de `decide` sobre la red concreta), `Loc.ext_tang`, `isAtom_iff`.
* **B7** nombres: 15 renombres (arriba). Se conservan `Dw`, `Dx`, `H`, `Hs`, `A₃`, `S₃`, `x₀…x₂`
  (notación del artículo o de la teoría de la información).
* **B8** `variable`/`omit`: **sin cambio, decisión razonada.** Los `omit … in` restantes son el mínimo
  idiomático (cambiarlos por `variable … in` no ahorra líneas). Una sección `NetworkData` compartida entre
  archivos exige empaquetar `f, w, ε` en una estructura y cambiaría los 522 enunciados.
* **B9** `Classical`: `scripts/drop_classical.py` quitó 7 de 36. Los 29 restantes son necesarios
  (`Quotient.mk` de un `Setoid` arbitrario, imágenes de conjuntos en `mixed`).
* **B10** docstrings: `#lint` (docBlame) en 0; docstrings revisados al leer cada módulo.

## V5: minimalidad de hipótesis

`scripts/drop_hyp.py`: 251 teoremas, 225 hipótesis explícitas, **0 deducibles** del resto con
`simp_all | grind | aesop | omega` (control positivo sembrado: detectado; negativo `H_nonneg`: no).
La lectura encontró además **4 hipótesis innecesarias pero no deducibles** (`0 < mass`), que V5 por
construcción no puede ver; los cuatro teoremas son ahora más fuertes.

## Métricas

Las metas son las de `PLAN_REVISION.md` ("Métricas de éxito"). La columna "¿Cumplida?" se añadió después, en la
tarea S1.7 de `PLAN_SEMINARIO.md`: la auditoría final (H-20) señaló que esta bitácora no marcaba sus metas
incumplidas.

| Métrica | Meta | Línea base (`1236b9b`) | Al cerrar R5 (`2d59f0b`) | ¿Cumplida? |
|---|---|---|---|---|
| Líneas de `ToposIA/` | ≤ 3,500 (−15 %) | 4,179 | 4,115 | **no**: −64 líneas (−1.5 %) de las −679 previstas |
| Advertencias (linters de Mathlib + `#lint`) | 0 | 0 | 0 | sí |
| Enunciados cambiados sin registrar | 0 | — | 0 | sí |
| Hipótesis deducibles (V5) | 0 | ? | 0 | sí |
| Mutantes muertos (V6) | ≥ 95 % de ≥ 40 | 7/7 | 49/49 | sí |
| Teoremas principales con testigo (V7) | todos | 3 | todos salvo `lemma_1_1`, `backprop` (diferenciabilidad) y `decided_invariant` | **no**; los tres testigos se añadieron en S1.7 (`scripts/Sanity.lean`) |
| Cifras de ejemplos cotejadas con Python (V8) | todas | 0 | todas | sí |
| Teoremas fortalecidos | — | — | 4 | — |

**Por qué no se alcanzó la meta de líneas.** Se golfeó prueba por prueba (B5, B6) y se fusionaron casos repetidos,
pero las pruebas más largas lo son por razones de fondo (casos de `decide` sobre redes concretas, inducciones
"debajo de una capa"). El recorte grande exige empaquetar `f, w, ε` en una estructura (decisión D6 de
`PLAN_SEMINARIO.md`, tarea S3.4), que en R4 se descartó (B8) por cambiar los 522 enunciados.
