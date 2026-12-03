# Topos-IA: análisis, correcciones y estado (v3)

Jorge Navani Bautista Serrano, investigador independiente. 2 de diciembre de 2026.

Terminología: *gavilla* = sheaf, *pregavilla* = presheaf (uso mexicano). Cada afirmación de este documento remite a
un teorema de Lean demostrado sin `sorry`; lo que no está demostrado se dice explícitamente (§6).

## 1. Historia corta

1. **Repositorio anterior** (`~/research/topos-ia`). Tenía formalizaciones correctas pero sueltas; no unificaba nada.
2. **v1.** Construyó la pregavilla de funcionamiento. La revisión hostil 1 encontró:
   * el topos no trabajaba;
   * la lógica era externa;
   * todo era vacío con estados exactos;
   * la simetría era degenerada;
   * la pérdida no era diferenciable.
3. **v2.** Respondió con:
   * el pegado en las fusiones;
   * subobjetos y valores de verdad;
   * un ejemplo con ruido;
   * redes equivariantes;
   * una pérdida `C^n`.
4. **v3 (este documento).** Revisión hostil 2 (§5) y sus correcciones.

## 2. Imprecisiones en la fuente (Belfiore–Bennequin, §1), con demostración

La red de prueba es el bloque residual `res`: `0 → 1 → 2 → 3` con el atajo `1 → 3`. La capa 3 es convergente, con
puntas 1 y 2.

| Afirmación de BB | Qué pasa | Teorema |
|---|---|---|
| `C` es la categoría (libre) de `Γ̄` y es un orden parcial | la categoría libre no es delgada | `not_thin` |
| §1.3: en `A★` y `A` "ponemos el producto" de las actividades entrantes | en el orden parcial no es funtorial: obliga a `proj₂ = f ∘ proj₁` en todo el producto; con `Bool` es falso | `product_not_functorial(_bool)` |
| Thm 1.2: puntas y tangs unidas por una flecha irreducible | falso | `not_irreducible` |
| Thm 1.2: `X` son árboles unidos en los puntos minimales | falso | `not_joined_minimal` |

En su lugar, en cada punto `y` se ponen los **pasos hacia adelante locales** en `↓y`, que son funtoriales por
construcción.

## 3. Qué es la pregavilla de funcionamiento, con precisión

* **En una capa ordinaria** `b`, un paso local está determinado por la actividad de `b` (`Loc.ext_layer`). Por eso
  **el estado de una capa es su actividad** (`states_layer`).
* **En una tang** `A`, un paso local está determinado por sus restricciones a las puntas (`Loc.ext_tang`): la tang
  se *inyecta* en las familias compatibles de las puntas, que son el valor en `A★` de la gavilla, por la cubierta
  de `J`.
* **En la gavilla:** `S(A★)` es exactamente el pegado de las puntas (`sheaf_star`), y `S(A) → S(A★)` es inyectiva
  (`tang_to_star_injective`) pero no sobreyectiva en general (`TipNet.tang_to_star_not_surjective`).
* **No es una biyección.** Si una punta se calcula a partir de otras puntas, la tang impone esa ecuación y las
  familias compatibles no (`TipNet.tang_not_limit`). La tang es "la fusión con sus ecuaciones" y `A★` es "el
  límite desnudo". *(La v2 afirmaba que en la tang estaba el límite. Era falso; está corregido.)*
* **Secciones globales** = pasos hacia adelante (`sectionsEquiv`). Para cada muestra hay una única sección con sus
  entradas (`section_input_unique`). El paso hacia adelante `fwd` que deriva el Lema 1.1 de BB (retropropagación)
  es una de esas secciones (`fwd_section`): **la retropropagación deriva una sección global de `X^w`**.

## 4. Lo que se demuestra (todo sobre el mismo objeto)

Orden de `X`: `x ≤ y` si y sólo si hay un camino de `y` a `x` en `Γ̄`. Las entradas son maximales y las salidas
minimales.

| # | Resultado | Teorema(s) |
|---|---|---|
| 1 | Topos: `Sh(C,J) ≃ Sh(X)`; `J` es la topología generada por las bifurcaciones | `cor_2`, `NetGeneration.J_eq_gen` |
| 2 | Funcionamiento (§3) | `sectionsEquiv`, `section_input_unique`, `fwd_section`, `Loc.ext_layer`, `Loc.ext_tang` |
| 3 | Datos: las observables son un cono sobre `X^w`; el estado de una capa es su actividad; los estados se hacen más gruesos hacia la salida | `obs_res`, `states_layer`, `states_mono` |
| 4 | **Pegado**: estados de la tang = ínfimo de los estados de sus puntas; `H(A) = H(t₁) + H(t₂ ∣ t₁)`; la información de la tang es la conjunta de las ramas | `states_tang`, `entropy_tang_two`, `mutualInfo_tang` |
| 5 | **Lógica interna**: `D_P`, `M_P = D_P ⊓ D_¬P` son subobjetos de `X^w`; valores de verdad globales = conjuntos inferiores; `⟦∃ s ∈ M_P⟧` = capas que no deciden `P`; el topos fuerza `¬∃ s ∈ M_P` en `y` si y sólo si toda capa minimal bajo `y` decide `P` | `truthEquiv`, `exists_mixed_eq_undecided`, `forces_not_mixed_iff` |
| 6 | Lógica e información a lo largo de la red: lo decidido, `H` y la información mutua con cualquier etiqueta crecen hacia las entradas | `decided_mono`, `entropy_monotone`, `mutualInfo_monotone`, `truth_monotone` |
| 7 | **Puente lógica ↔ información**: `y` decide `P` si y sólo si sus estados refinan la etiqueta de `P`; entonces `H(P ∣ y) = 0` e `I(y ; P) = H(P)`. **Recíproco**: si la ley carga todas las muestras, `I(y ; P) = H(P)` implica que `y` decide `P`. Decidir es tener información completa | `decided_iff_le_label`, `mutualInfo_of_decided`, `le_of_condEnt_eq_zero`, `decided_iff_mutualInfo` |
| 8 | Simetría: en una red equivariante `run (h•ω) = h • run ω`, los estados son invariantes y lo decidido es estable | `run_smul`, `states_smul`, `decided_smul` |
| 9 | Aprendizaje: decidir ⟺ verdad booleana de la fórmula QLL `⋀_c (m_c − 1/2)` (y no decidir ⟺ verdad de su negación); la pérdida es un log-sum-exp plano a distancia `log k/p` de su valor exacto, y a partir de la dureza `2 log |Ω|` es negativa exactamente cuando el punto decide (teorema del signo); átomos suaves = duros en asignaciones duras; el paso hacia adelante y la pérdida son `C^m` en los pesos de la red | `decided_iff_semB`, `not_decided_iff_semB_neg`, `decidedLoss_neg_iff_of_card`, `decided_loss_approx`, `softAtoms_hard`, `fwd_contDiff`, `network_loss_contDiff` |

`Γ.topos_ia` (`ToposIA/Main.lean`) reúne los puntos 1–9 para toda red, todos los pesos y todo conjunto finito de
datos.

### Ejemplos (`ToposIA/Examples/XorNet.lean`, `ToposIA/Examples/TipNet.lean`): no vacuidad y huecos reales

**Red `xn`.** Datos `d` (capa 0), **ruido** `n` (capa 1), `2 = d xor n` y `3 = d`. En el orden de `X`, la tang de
`2` está **arriba** de sus puntas (las dos entradas) y de la capa `2`.

* `decided_tang`: la tang decide **toda** proposición, porque sus puntas son las dos entradas.
* `nonvacuous`: `P = "d"` se decide en los datos y en la tang, y **no** en `d xor n`, que está debajo de la tang.
* `merge_destroys_information`: **en números**, con la ley uniforme, la información sobre el dato es `log 2` en la
  capa de datos y en la tang, y **`0`** en `d xor n` (cifrado de un solo uso). **La función de fusión destruye lo
  que la tang sabía.** Nada se pierde para luego recuperarse: la información sólo crece hacia arriba
  (`mutualInfo_monotone`).
* `synergy`: `Q = "d xor n"` no lo decide ninguna punta, pero sí la tang. Es el ejemplo canónico de sinergia de
  Williams–Beer (2010), no un hallazgo.
* `excluded_middle_fails`: para `U = "P no está decidido"`, `U ∨ ¬U` es falso en la tang. Es una instancia de
  `DoubleNeg.notMem_sup_compl`: el tercero excluido falla en todo poset con dos puntos comparables, sin importar los
  datos.

**Red `tn`.** `tang_not_limit`: la tang no es el límite de sus puntas.

## 5. Revisión hostil 2: qué se atacó y qué pasó

| Ataque | Veredicto | Acción |
|---|---|---|
| "En la tang está el límite de las puntas" (afirmado en `Functioning`, `Errata`, `Main` y la v2 de este análisis) | **falso** | contraejemplo formal `tang_not_limit`; se demostró la parte verdadera (`Loc.ext_tang`, inyectividad); se corrigieron los cuatro textos |
| "Ninguno de estos resultados vale para un punto arbitrario" (`Gluing`) | sin demostrar | se reemplazó por el contraste demostrado: la capa convergente pierde `P` y su tang no |
| "¿Qué es un estado?" | no estaba caracterizado | `states_layer`: el estado de una capa es su actividad |
| "La lógica interna es intuicionista" sin ejemplo | sin evidencia | `excluded_middle_fails` en datos concretos (después se vio que no depende de los datos: `DoubleNeg.notMem_sup_compl_Iic`) |
| "Lógica e información sólo comparten `obs`" | cierto | puente: decidir ⇒ información completa (`mutualInfo_of_decided`) |
| "Lógica e información son equivalentes sólo en una dirección" | cierto en v3 | recíproco demostrado: `decided_iff_mutualInfo` |
| "`Backprop` tiene su propio paso hacia adelante, sin relación con `X^w`" | cierto | `fwd_section`: es una sección global de `X^w` |
| Referencias a archivos y experimentos que no existen en este repositorio | cierto | quitadas (`Backprop`, `NetGeneration`, `Graded`, `VigneauxSite`) |
| "El teorema principal es una conjunción" | cierto, por diseño | ahora cada conjunción es un resultado sobre la misma red y los ejemplos muestran que no es vacía |

## 5b. Revisión hostil 3 (más personalidades, con pruebas automáticas)

| Revisor | Ataque | Veredicto | Acción |
|---|---|---|---|
| auditor de Lean | ¿todo nombre citado en la documentación existe? (script con `#check` de cada identificador) | 2 referencias rotas (Errata.product_not_functorial y lemma_3_2_model_false, nombres que no existían) | corregidas |
| auditor de Lean | pruebas de mutación: `Decided := True`, sin ecuaciones de capa, `states := ⊤`, `Hs := 0`, `J` trivial en `A★`, `mixing := 0`, sin la arista tang → capa | los 7 mutantes rompen la compilación | ninguna. Matiz: rompen en la primera prueba que los usa; la garantía semántica la dan los ejemplos con números (`nonvacuous`, `merge_destroys_information`, entonces information_lost_and_recovered, `tang_not_limit`), que serían falsos bajo cada mutante |
| ingeniero | ¿compila un clon limpio con sólo lo versionado? | sí: `./build.sh` pasa en el clon | ninguna; falta `LICENSE` (decisión del autor) |
| practicante de ML | `Trainable` usa `fwd (F ω)` (datos absorbidos en las capas), sin relación demostrada con `run` y los estados | cierto | `run_eq_fwd`, `states_layer_fwd`: el paso absorbido es la corrida de la pregavilla y los estados son su núcleo |
| practicante de ML | ReLU no es `C^1` | cierto | documentado: con ReLU, `m = 0` (pérdida continua, no diferenciable) |
| teórico de topos | el "∃" interno está definido a mano | cierto | `existsTruth_eq_range`: es la imagen categórica (`Subfunctor.range`) de `S → 1` |
| teórico de topos | los "valores de verdad globales" se calculan en `PSh(X)`, no en `Sh(C,J)` | cierto, pero equivalentes | nota: la equivalencia `cor_1` preserva el objeto terminal y sus subobjetos; esa transferencia no está formalizada |

## 5c. Revisión de código completa y licencia

* **Licencia:** GPL-3.0-or-later (texto oficial en `LICENSE`) y encabezado de copyright en cada archivo.
* **Estilo:** se activó el conjunto estándar de linters de Mathlib (`weak.linter.mathlibStandardSet`). Las 339
  advertencias se corrigieron:
  * 313 líneas de más de 100 caracteres (reacomodo verificado palabra por palabra y particiones de código revisadas
    a mano);
  * 9 `simp` flexibles, ahora `simp only`;
  * 6 `show`, ahora `change`;
  * 7 `open scoped Classical`, ahora `open scoped Classical in` sólo en las 36 declaraciones que lo necesitan;
  * 3 hipótesis de instancia que no se usaban en el enunciado.
* **`build.sh`** trata toda advertencia como error (`lake build --wfail`) y verifica que exista cada nombre citado
  en la documentación (`scripts/check_names.py`, 128 nombres).
* **Mutaciones:** `scripts/mutation.py` restaura cada archivo sin tocar git; los 7 mutantes siguen muriendo después
  de la revisión.

## 5d. Revisión línea por línea y verificación salvaje (`PLAN_REVISION.md`, R0–R5)

Detalle por módulo en `REVISION_LOG.md`; cambios de enunciado en `CAMBIOS_DE_ENUNCIADOS.md`.

| # | Verificación | Resultado |
|---|---|---|
| V1 | 522 enunciados congelados (`scripts/Freeze.lean`) | todo cambio registrado; 0 sin registrar |
| V2 | axiomas de **todas** las declaraciones | sólo `propext`, `Classical.choice`, `Quot.sound` |
| V3 | clon limpio, `.lake/build` de ToposIA vacío, `build.sh` completo | verde (~76 s); halló una cita rota en la bitácora |
| V4 | `#lint` de Batteries | 0 hallazgos |
| V5 | minimalidad de hipótesis (`scripts/drop_hyp.py`) | 225 hipótesis, 0 deducibles; la lectura halló 4 innecesarias (`0 < mass`): `truth_mem`, `truth_eq_one_iff` (×2), `truth_monotone` son ahora más fuertes |
| V6 | mutación (`scripts/mutation.py`) | **49/49 mutantes muertos** (orden invertido, `∩`/`∪`, `∀`/`∃`, aristas del fork, constantes de la entropía, semánticas de QLL, ejemplos) |
| V7 | testigos de no vacuidad (`scripts/Sanity.lean`) | verde |
| V8 | oráculo independiente en Python | ejemplos + 400 redes aleatorias, 0 fallos |
| V9 | `maxHeartbeats` a la mitad (100000), tiempo por archivo | los 25 módulos pasan; el más lento 2.4 s (`Backprop`) |
| V10 | nombres citados en documentos (`check_names.py`) | 0 rotos |

**Código.** 4,179 → 4,115 líneas con dos lemas nuevos que eliminan duplicados (`val_run_eq`,
`approx_step`); 15 renombres a la convención de Mathlib; 7 de 36 `Classical` innecesarios quitados;
imports sin sentido de `Conditioning` corregidos.

**Límites honestos de esta verificación.**
* Un mutante "muerto" significa que la compilación falla, no siempre que un teorema se vuelva falso:
  algunos mueren porque se rompe una prueba (p. ej. `softAssign` sin softmax rompe la prueba de
  suavidad, pero ningún teorema afirma que `softAssign` sea una ley de probabilidad).
* V5 sólo ve hipótesis *deducibles* por táctica automática; las *innecesarias pero no deducibles*
  dependen de la lectura humana (así se hallaron las cuatro de arriba).
* B8 (sección `NetworkData` compartida) no se hizo: exigiría cambiar los 522 enunciados.

## 6. Huecos señalados: resueltos y abiertos

1. **La gavilla en `A★`: resuelto** (`ToposIA/Star.lean`). Para toda gavilla en `(C, J)`, una sección en `A★` es
   una familia compatible de secciones en las puntas, con pegado único (`sheaf_star`). En la gavilla de actividad,
   los valores en `X` son los pasos locales (`sheafVal`, `sheafVal_res`), la restricción `S(A) → S(A★)` es inyectiva
   (`tang_to_star_injective`) y en la red `tn` no es sobreyectiva (`tang_to_star_not_surjective`).
2. **Recíproco del puente: demostrado** (`decided_iff_mutualInfo`, con ley de soporte completo). La hipótesis es
   necesaria en la prueba: una muestra de masa cero puede compartir estado con muestras del otro lado sin costo de
   información (ejemplo no formalizado).
3. **Números: resuelto** (`merge_destroys_information`): `log 2` en la tang y en los datos, `0` en `d xor n`, que está
   debajo de la tang. La lectura anterior, "`log 2 → 0 → log 2` a lo largo de la red", era falsa (AUDITORIA_FINAL,
   H-02).
4. **Sin ruido es vacío.** Con capas inyectivas, sin ruido ni cuantización, toda capa separa todas las muestras. Es
   un hecho, no un defecto.
5. **Agrupamientos.** La monotonía no vale para agrupamientos arbitrarios hechos en cada capa por separado; sí vale
   para agrupamientos que son función de lo que ve la capa (`decided_of_coarsening`).
6. **Vigneaux.** Sólo está la mitad fácil (`[H] ≠ 0` equivale a `H ≠ 0`).
7. **Pérdida y pesos: resuelto** (`ToposIA/Trainable.lean`). El paso hacia adelante es `C^m` en todos los pesos
   a la vez si las capas lo son (`fwd_contDiff`). Los estados suaves son un softmax de puntajes de la actividad de
   `y` (por ejemplo `−β‖x − μ_c‖²`), y la pérdida "`y` decide `P`" es `C^m` en los pesos
   (`network_loss_contDiff`). Falta un detalle: que el softmax tienda a la asignación dura cuando los puntajes se
   afilan no está formalizado.
8. **Fuera de alcance:** `Ω` infinito y la convergencia del entrenamiento.

## 7. Autores

| Autor | Uso |
|---|---|
| Belfiore–Bennequin | sitio, topos, Thm 1.2, Lema 1.1, Lema 3.2 (corregidos en §2–3) |
| Baudot–Bennequin, Vigneaux | entropía como cociclo, regla de la cadena, coborde local |
| Flinkow et al. | lógica cuantitativa (QLL) |
| Caramello–Lafforgue | topología generada (Thm III.1.5) |
| Caicedo | lectura geométrica de la doble negación (`DoubleNeg`) |

## 8. Verificación

`./build.sh`:

1. compila sin advertencias;
2. prohíbe `sorry`, `admit`, `native_decide` y `axiom`;
3. imprime `#print axioms` de cada resultado citado y exige sólo `propext`, `Classical.choice` y `Quot.sound`;
4. vuelve a verificar cada módulo con `leanchecker`;
5. comprueba que todo nombre citado en los documentos exista.

`scripts/verify.sh` añade V1, V2, V4, V7 y V8 (y V6 con `MUTATION=1`); ver §5d.

Lean 4.33.1, Mathlib `0df444a3`.
