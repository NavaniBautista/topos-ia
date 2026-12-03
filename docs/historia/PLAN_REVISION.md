# Plan de revisión línea por línea: hermoso, correcto y corto, con verificación salvaje

Jorge Navani Bautista Serrano. 2 de diciembre de 2026.

**Línea base** (commit `1236b9b`):
* 25 módulos, 4,179 líneas, 388 declaraciones;
* 0 advertencias con los linters de Mathlib;
* sólo axiomas estándar;
* 7/7 mutantes muertos.

**Objetivo:**
* **correcto:** ningún enunciado cambia sin que se registre, y cada uno es tan fuerte como se pueda;
* **corto:** menos líneas sin perder nada;
* **hermoso:** se lee como Mathlib.

**Regla de oro.** Cada cambio pasa por la verificación completa (V1–V9) antes del commit. Si un cambio de belleza
altera un enunciado, se revierte o se registra en `CAMBIOS_DE_ENUNCIADOS.md` con su justificación.

---

## Parte I: la verificación salvaje (se construye primero, se corre siempre)

| # | Verificación | Qué atrapa | Herramienta | Criterio |
|---|---|---|---|---|
| V1 | **Congelar enunciados**: volcar el tipo de las 388 declaraciones (`#check`/`ppExpr` con nombres completos) y comparar contra la instantánea | refactorizaciones que cambian lo que se demuestra | `scripts/freeze.lean` + `diff` | diff vacío, o cada diferencia registrada |
| V2 | **Axiomas de *todas* las declaraciones**, no sólo de una lista | `sorryAx` o axiomas escondidos en lemas auxiliares | script que genera `#print axioms` para las 388 | sólo `propext`, `Classical.choice`, `Quot.sound` |
| V3 | **Núcleo independiente**: `leanchecker` por módulo, en un clon limpio, con `.lake/build` borrado | `.olean` viejos y archivos no versionados | `build.sh` en un clon nuevo | pasa desde cero |
| V4 | **Linters de entorno de Batteries** (`#lint`): `docBlame`, `unusedArguments`, `simpNF`, `defLemma`, `dupNamespace`, `checkType`, `synTaut`… | hipótesis sobrantes, `simp` lemmas mal formados, declaraciones sin documentar | `#lint in ToposIA` | 0 hallazgos |
| V5 | **Minimalidad de hipótesis**: borrar automáticamente cada hipótesis de cada teorema y recompilar | hipótesis innecesarias (teoremas más débiles de lo posible) | `scripts/drop_hyp.py` | cada hipótesis sobrante se quita (el teorema queda más fuerte) o se justifica |
| V6 | **Mutación ampliada**: de 7 a ≥ 40 mutantes generados (invertir `≤`, cambiar `⊓`/`⊔`, `∀`/`∃`, quitar una arista del fork, `true`/`false` en ejemplos, constantes en entropía, cuerpos de definición por `default`) | teoremas vacuos o ejemplos que no prueban lo que dicen | `scripts/mutation.py` | tasa de muerte ≥ 95 %, y cada sobreviviente explicado |
| V7 | **No vacuidad de cada teorema con hipótesis**: instanciar sobre `XorNet`/`TipNet` y mostrar que las hipótesis se cumplen | hipótesis contradictorias que hacen el teorema trivialmente cierto | `Sanity.lean` con un `example` por teorema principal (incluye `topos_ia` aplicado a `XorNet` con ley uniforme) | cada teorema principal tiene un testigo |
| V8 | **Oráculo externo**: recalcular en Python, de forma independiente, las cifras de los ejemplos (`log 2 → 0 → log 2`, la tabla de verdad de `tang_not_limit`, los estados de cada capa) | errores de modelado del ejemplo en Lean | `scripts/oracle.py` (enumeración exhaustiva) | Python y Lean coinciden |
| V9 | **Presupuesto de rendimiento**: `maxHeartbeats` a la mitad y perfil de tiempos por archivo | pruebas frágiles o lentas | `set_option maxHeartbeats 100000` en la compilación de verificación, `lake build -v` con tiempos | ninguna prueba cerca del límite; tiempo total registrado |
| V10 | **Documentación ↔ código**: cada nombre citado existe (ya está), y cada afirmación de los docstrings de `Main`/`ANALISIS` apunta a un teorema cuyo enunciado dice eso | docstrings que prometen más que el enunciado | `check_names.py` + lectura con checklist (Parte III) | 0 nombres rotos; checklist firmada por módulo |

---

## Parte II: acortar y embellecer (de lo estructural a lo local)

| # | Tarea | Dónde | Ganancia estimada |
|---|---|---|---|
| B1 | **Constructor de redes a partir de una lista de aristas** (`Γ.ofEdges n l`), con `no_loop` y `directed` demostrados una sola vez (aristas crecientes) | `res` (`Site`), `xn`, `tn` (`Examples`) | −40 líneas; ejemplos nuevos en 3 líneas |
| B2 | **Lemas de alcance genéricos**: `sink`, `le_two`, `le_zero` → un lema "lo que hay bajo `b`" calculable por `decide` | `Examples` (duplicados en `XorNet` y `TipNet`) | −50 líneas |
| B3 | **Una sola inducción "debajo de una capa"**: `Loc.ext_layer` y `Loc.ext_tang` comparten el bloque `below`; factorizarlo | `Gluing` | −25 líneas |
| B4 | **Imports precisos**: reemplazar `import Mathlib` (4 archivos) por los módulos necesarios | `Site`, `Graded`, `Generation`, `Invariance` | compilación más rápida y dependencias explícitas |
| B5 | **Golf automático con red de seguridad**: para cada prueba, probar candidatos más cortos (`grind`, `simp_all`, `aesop`, `omega`, `exact?`, `fun_prop`) con tiempo límite; aceptar sólo si V1 da diff vacío y la prueba es más corta | las 388 | −10 a −20 % de líneas de prueba |
| B6 | **Revisar las 10 pruebas más largas a mano**: `lemma_1_1` (59), `Loc.ext_tang` (50), `regularEquiv` (39), `tang_to_star_not_surjective` (37), `synergy` (37), `approx` (34), … | varios | más legibles, menos `have` intermedios |
| B7 | **Nombres según la convención de Mathlib**: `snake_case` para teoremas, `lowerCamelCase` para definiciones, nombres que describen el enunciado (`decided_iff_le_label` ✓; revisar `ψ`, `fam`, `s₂`, `c3`, `h₂`, `ψ_res`…) | todos | consistencia; nombres duplicados (`mass`, `truth_eq_one_iff`) en espacios distintos documentados |
| B8 | **Variables y `omit`**: reorganizar bloques `variable` para no necesitar `omit … in` y no repetir las mismas cuatro líneas de `variable` en 10 archivos (una sección `NetworkData` común) | todos los módulos de red | −40 líneas de preámbulo |
| B9 | **`open scoped Classical in` (36)**: sustituir por hipótesis de decidibilidad explícitas donde el enunciado lo permita | `VigneauxSite`, `Learning`, `Information`, `Bridge` | enunciados más honestos |
| B10 | **Docstrings**: una línea de resumen en inglés matemático preciso; sin repetir lo que dice el tipo; referencias a la fuente (`BB §1.3`, `Vigneaux (17)`) uniformes | todos | más cortos y más claros |

---

## Parte III: lectura línea por línea (checklist por módulo)

Orden de dependencias:

1. `Site`
2. `Errata`
3. `Generation`, `NetGeneration`
4. `Backprop`, `Functioning`
5. `Data`
6. `Graded`, `DoubleNeg`, `Logic`, `Internal`
7. `Entropy`, `Conditioning`, `VigneauxSite`, `Information`
8. `Gluing`, `Star`
9. `Bridge`
10. `Invariance`, `Symmetry`
11. `QLL`, `Learning`, `Trainable`
12. `Examples`
13. `Main`

Para **cada** declaración se marca en `REVISION_LOG.md`:

- [ ] **Enunciado.** ¿Dice lo que el docstring y `ANALISIS.md` afirman? ¿Es el más fuerte posible (V5)? ¿Hay un testigo de no vacuidad (V7)?
- [ ] **Prueba.** ¿Es la más corta legible? ¿Hay pasos frágiles (`simp` sin `only`, índices numéricos, `rfl` dependientes de la implementación)?
- [ ] **Nombre** y **docstring**: según la convención, sin afirmaciones de más.
- [ ] **Dependencias.** ¿Se usa? Si nadie la usa y no es un resultado, se borra.
- [ ] **Fuente.** Si cita un artículo, ¿la sección y la ecuación son correctas? (Se coteja con el texto de BB, Vigneaux, Flinkow y Caramello–Lafforgue.)

---

## Parte IV: orden de ejecución y entregables

| Fase | Contenido | Entregable |
|---|---|---|
| R0 | Construir V1 (congelar), V2, V4, V7, V8 **antes** de tocar el código | `scripts/freeze.lean`, `axioms_all`, `Sanity.lean`, `oracle.py`; instantánea `snapshot/statements.txt` |
| R1 | Correr la verificación sobre la línea base; arreglar lo que encuentre V4/V5/V7/V8 | commit "hallazgos de la verificación" |
| R2 | Estructural: B1, B2, B3, B4, B8 | commit por tarea, V1 con diff vacío |
| R3 | Golf automático B5 con red de seguridad | commit con tabla antes/después |
| R4 | Lectura línea por línea (Parte III) + B6, B7, B9, B10 | `REVISION_LOG.md` completo |
| R5 | V6 ampliado (≥ 40 mutantes), V3 en clon limpio desde cero, V9 | informe final en `ANALISIS.md` §5d |

**Métricas de éxito:**

| Métrica | Hoy | Meta |
|---|---|---|
| Líneas | 4,179 | ≤ 3,500 (−15 %) sin perder ningún teorema |
| Advertencias (Mathlib + `#lint`) | 0 | 0 |
| Enunciados cambiados sin registrar | — | 0 |
| Hipótesis sobrantes | ? | 0 |
| Mutantes muertos | 7/7 | ≥ 95 % de ≥ 40 |
| Teoremas principales con testigo | 3 | todos |
| Cifras de ejemplos cotejadas con Python | 0 | todas |

**Riesgos:**
* El golf automático puede producir pruebas más cortas pero opacas. Se acepta sólo si se leen bien.
* Cambiar `open scoped Classical in` por hipótesis explícitas puede complicar el uso. Se decide caso por caso.
* Reducir imports puede romper instancias. V1 lo detecta.
