# Auditoría final: ocho expertos contra Topos-IA

Jorge Navani Bautista Serrano. 2 de diciembre de 2026. Commit auditado: `2d59f0b`, con la verificación V1–V10 en
verde.

**Método.**
* Se leyeron completos los 25 módulos (4,115 líneas), los seis documentos de la raíz y los scripts de verificación.
* Se cotejaron las afirmaciones sobre las fuentes con el texto original: BB §1.3 y Lema 3.2; Flinkow et al.
  Def 3.6–Thm 3.7; Caramello–Lafforgue Thm III.1.5.
* Tres hallazgos se comprobaron con **sondas en Lean** que compilan contra la biblioteca
  (`lake env lean scripts/AuditProbes.lean`). Otro se comprobó compilando dos módulos modificados.

Cada hallazgo trae su evidencia (archivo:línea o sonda) y una corrección.

| Severidad | Qué significa |
|---|---|
| **CRÍTICO** | un experto lo señalaría en la primera sesión y desacredita el trabajo |
| **MAYOR** | debilita el trabajo o su enseñanza |
| **MENOR** | pulido |

## Veredicto

**Las matemáticas son correctas.** Ningún teorema demostrado es falso, el núcleo en Lean es sólido y la
verificación es inusualmente buena.

Lo que no está a la altura es el **relato**:
* dos de los ejemplos estrella dicen más de lo que demuestran;
* la codificación del aprendizaje está degenerada;
* el topos aparece más en las palabras que en las pruebas;
* no existe material con el que un humano pueda aprender sin el autor al lado.

Nada de esto exige demostrar teoremas difíciles. Exige decir la verdad con precisión, cortar lo decorativo y
escribir para personas.

## Lo que sobrevive a los ocho y hay que defender

| Resultado | Por qué vale |
|---|---|
| Fe de erratas de BB §1: `not_thin`, `product_not_functorial_bool`, `not_irreducible`, `not_joined_minimal` | contraejemplos formales a afirmaciones publicadas |
| Pregavilla de pasos locales: la tang se inyecta en sus puntas (`Loc.ext_tang`), pero no es su límite (`tang_not_limit`, `tang_to_star_not_surjective`) | dice con precisión qué es el fork de BB: `A★` es el límite desnudo y `A` es la fusión con sus ecuaciones |
| `Sh(C,J) ≃ PSh(X) ≃ Sh(X)` (`cor_1`, `cor_2`), vía el lema de comparación de Mathlib | el puente de BB a la topología, verificado |
| Fórmula cerrada de Caramello–Lafforgue para cualquier categoría (`mem_gen_iff`), y `J_eq_gen` | matemática general con calidad de Mathlib; candidata a contribuirse |
| Puente lógica ↔ información (`decided_iff_mutualInfo`) | enunciado limpio, demostrado en ambas direcciones, con la hipótesis que hace falta |
| Lema 1.1 de BB (`lemma_1_1`) | la fórmula de suma sobre caminos, en general |
| Simetría (`finrank_invWeights`, `translation_invariant_iff_conv`) | material didáctico de primera: # parámetros = # órbitas, y CNN = convolución |
| La cultura de verificación: enunciados congelados, mutación, oráculo independiente | rara en este campo; es el sello del proyecto |

---

## 1. La teórica de topos

> "Muéstrenme un teorema que *use* el topos."

**H-01 (MAYOR) El topos es contabilidad, no motor.**
* Todo el contenido de `Data`, `Logic`, `Information`, `Gluing` y `Bridge` es la teoría de una **familia monótona
  de particiones** de Ω indexada por el poset X (`states_mono`): una filtración.
* Ninguna prueba de esos módulos usa `J`, las gavillas ni el clasificador de subobjetos. `J` sólo aparece en
  `Site`, `NetGeneration` y `Star`.
* La lógica interna se calcula en `PSh(X)`. Su transferencia a `Sh(C,J)` por `cor_1` no está formalizada
  (ANALISIS §5b lo admite).

*Corrección:*
1. Decirlo en la primera página y en la primera sesión: el topos es el lenguaje correcto; los teoremas son de orden
   y de información.
2. Hacer explícito el objeto central. Lo que decide cada punto es una subálgebra booleana de 𝒫(Ω), y
   `decided_mono` dice que esas subálgebras forman una pregavilla de álgebras booleanas sobre X.
3. Opcional: formalizar la transferencia a `Sh(C,J)`.

**H-02 (CRÍTICO) "Decidido, perdido y recuperado por pegado" cuenta mal el ejemplo.**

*Por qué es falso.*
* En el orden de X la tang está **arriba** de la capa convergente y de sus puntas (`lpt_le_tang`, `tip_le_tang`).
  No viene después de la pérdida, viene antes.
* En `xn` las puntas de la tang son las dos entradas, así que la tang **decide toda proposición** (sonda 1). Por eso
  `decided_tang` y la tercera parte de `synergy` son triviales.
* "Recuperado" no describe ningún cómputo: en la tang la información nunca se perdió.
* Leído como una secuencia en el tiempo, "log 2 → 0 → log 2" contradice el propio `mutualInfo_monotone` del
  proyecto.

*Lo que el ejemplo sí muestra:* **la función de fusión puede destruir lo que sus entradas sabían juntas** (cifrado
de un solo uso).

*Evidencia:* `ToposIA/Examples.lean:46-47` y `:110`; `ToposIA/Main.lean:44-47`; `README.md:51`; `ANALISIS.md:80`.

*Corrección:*
* reescribir el relato como "disponible antes de la fusión, destruido por ella";
* añadir el teorema honesto (la tang de `xn` decide todo);
* renombrar information_lost_and_recovered.

**H-03 (MAYOR) El tercero excluido falla por el poset, no por los datos.** En el topos de pregavillas de cualquier
poset con `x < y`, el abierto `U = ↓x` no cumple `U ∨ ¬U` en `y` (sonda 3, sin datos). `excluded_middle_fails` es
sólo una instancia. Decir que "la lógica interna no es booleana *sobre estos datos*" sugiere que los datos
importan.

*Corrección:* demostrar el lema general en `DoubleNeg` y dejar el de `xn` como ilustración.

## 2. El revisor de Mathlib

> "Correcto y verificado. Ilegible para quien no lo escribió."

**H-04 (MAYOR) Imports viejos.** `Bridge`, `Symmetry` y `Examples` importan `Learning` (y con ella QLL y el análisis
real) sin usar nada de ella. Quedó así cuando `decided_iff_separates` pasó a `Logic` en R4.
* *Comprobado:* `Bridge` y `Symmetry` compilan con `import ToposIA.Logic` en su lugar.
* En `Examples`, la búsqueda de nombres de `Learning` no da ninguno.
* La afirmación de B4 ("imports precisos") dejó de ser cierta.

*Corrección:* cambiar los imports y añadir a la verificación un chequeo de imports mínimos entre módulos propios.

**H-05 (MAYOR) La teoría depende de los ejemplos.** `ToposIA/Star.lean:6` importa `ToposIA.Examples`. Así,
`sheaf_star` y `tang_to_star_injective`, que son generales, sólo existen después de compilar `xn` y `tn`.

*Corrección:*
* partir `Star` en una parte general, que va antes de los ejemplos, y la parte de `tn`, que va con ellos;
* mover los ejemplos a `ToposIA/Examples/`.

**H-06 (MAYOR) Enunciados ilegibles.**
* `f w ε` aparece 161 veces.
* `(G := xn) f (fun _ => ()) ε` aparece 33 veces en `Examples`.
* Diez archivos repiten el mismo bloque `variable` de cuatro líneas (B8 se pospuso).

En un seminario, los enunciados son la interfaz.

*Corrección (decisión D6 del plan):*
* empaquetar la red y los datos en estructuras, para escribir algo como `N.Decided y P`;
* recongelar V1 con una tabla de correspondencia entre nombres viejos y nuevos.

**H-07 (MAYOR) Choques de nombres.**

| Nombre | Significados |
|---|---|
| `E` | `Γ.E` (`ToposIA/Site.lean:82`) es la relación de aristas de Γ̄; en todos los demás módulos `E` es la familia de espacios de actividades. Se ve `simpa [Γ.E]` junto a `{E W : G.V → Type}` |
| `G` | la red en todo el proyecto; un grupo en `Invariance` |
| `H` | la entropía; un grupo en `Symmetry` |
| `X` | el poset; una observable en `Entropy`; una partición en `VigneauxSite` |
| `f` | las capas; una función cualquiera en `Graded` |

Además hay definiciones globales de una letra: `Γ`, `X`, `R`, `E`, `J`, `U`, `ι`.

*Corrección:* renombrar los choques (no la notación del artículo) y publicar una tabla de notación.

**H-08 (MENOR) `topos_ia` y pruebas opacas.**
* `topos_ia` es una conjunción de 16 cláusulas. Su docstring cita teoremas que no están en el enunciado:
  `sheaf_star` (`ToposIA/Main.lean:30`) y `network_loss_contDiff` (`:41`).
* `Hs_antitone` se prueba con `grind`, opaco para enseñar. La prueba humana cabe en una línea: `local_coboundary`
  más `act_nonpos`.

## 3. El practicante de aprendizaje profundo

> "¿Esto me dice algo de mi red?"

**H-09 (CRÍTICO) La codificación QLL de "decide" está degenerada.**

*Problema principal.* Los átomos de mezcla son conteos ≥ 0, así que la fórmula vive en la frontera 0. Con la
semántica booleana de Flinkow et al. (Def 3.6, transcrita fielmente: `¬φ` es verdadera si `⟦φ⟧∞ ≥ 0`), **la
negación de "y decide P" es verdadera para toda red, todo punto y toda proposición** (sonda 2).

*Consecuencias.*
* `QLL.eventually_true` nunca se aplica, porque exige `⟦φ⟧∞ < 0`.
* La cota es demasiado floja. `decided_loss_approx` acota el error por `k·log 2/p`. Pero log-sum-exp es asociativa,
  así que la conjunción anidada de `k+1` átomos es un LSE plano con error a lo más `log(k+1)/p`: la cota actual es
  `log(2^k)` contra `log(k+1)`.
* Artefacto de diseño: `decidedFormula` necesita un átomo inicial arbitrario `i`, que queda duplicado
  (`ToposIA/Learning.lean:145-147`, `ToposIA/QLL.lean:85`).

*Corrección (barata).*
* Usar átomos desplazados, mezcla − 1/2: son negativos si y sólo si el estado no mezcla.
* Esto da un **teorema del signo** exacto: si `p > 2·log k`, entonces pérdida suave < 0 si y sólo si `y` decide
  `P`.
  * Si decide, la pérdida es a lo más `−1/2 + log k/p < 0`.
  * Si no decide, es al menos `1/2`, porque LSE ≥ max.
* Una conjunción n-aria, sin átomo arbitrario.

*Alternativa (decisión D5):* usar como pérdida `H(P ∣ estados suaves)`, que el puente ya conecta con decidir.

**H-10 (MAYOR) Con activaciones reales, "decidir" es trivial.**
* Las capas inyectivas separan todas las muestras (lo admite ANALISIS §6.4).
* La teoría sólo muerde con ruido o cuantización, y en el núcleo eso es una línea (`decided_of_coarsening`).
* El repositorio anterior registró experimentos con modelos reales, varios con predicciones que **fallaron**. No
  están conectados con estas definiciones.

*Corrección:* una sesión de laboratorio honesta.
* Una red pequeña real, con estados por cuantización.
* Medir "decidir" e información por capa con el oráculo de Python.
* Mostrar también lo que falla.

**H-11 (MENOR) No hay retropropagación propiamente dicha.** `backprop` y `lemma_1_1` son la regla de la cadena hacia
adelante (suma sobre caminos); falta el paso adjunto (modo inverso). Para llamarlo "retropropagación" hay que
formalizar el adjunto o poner una nota.

## 4. El teórico de la información

> "Baudot–Bennequin y Vigneaux demostraron algo difícil. Aquí está la parte fácil con el nombre de la difícil."

**H-12 (CRÍTICO) "La red porta una clase de información no trivial" sólo dice que H ≠ 0.**
* Con ⊤ en la estructura, toda 0-cocadena es constante y todo coborde es 0 (`coboundary_eq_zero`). Así que
  `network_entropy_class_ne_zero` dice: si la entropía no es 0, no es 0 en H¹.
* El docstring lo confiesa en su segunda frase, pero el titular vende otra cosa (`ToposIA/Information.lean:30`,
  `:119`).
* El contenido real de esa teoría no está: H¹ generado por H, es decir, la caracterización cohomológica de la
  entropía.

*Corrección:*
* un titular honesto: "la mitad fácil; los cobordes se anulan";
* la mitad difícil se presenta como problema abierto del seminario, no como resultado.

**H-13 (MENOR) La sinergia de XOR no es nueva.** Es el ejemplo canónico de la descomposición de información parcial
(Williams–Beer, 2010). Hay que citarla y no presentarla como hallazgo.

## 5. El lógico

> "Cuidado con las palabras: 'decidir' ya tiene dueño."

**H-14 (MAYOR) "y decide P" choca con "P es decidible" (computabilidad).** Lo que se define es **medibilidad**: `P`
es unión de estados de `y` (`decided_iff_saturated`). Para lógicos y probabilistas, "P es medible respecto a y" o
"y determina P" se entiende de inmediato.

*Corrección:* el nombre en Lean puede quedarse, pero las notas deben decir "medible" o "determina" y explicar de
dónde viene el nombre.

**H-15 (MENOR) La semántica "booleana" de QLL no es booleana en 0.** Cuando `⟦φ⟧∞ = 0`, φ y ¬φ son verdaderas a la
vez. Viene de Flinkow et al. (Def 3.6, verificada en el texto, p. 7), no es un error de transcripción. Pero hay que
advertirlo, y la corrección de H-09 lo evita.

## 6. La lectora fiel de Belfiore–Bennequin

> "Si Bennequin está en la sala, cada atribución tiene que sostenerse."

**H-16 (MAYOR) Lo que aquí se llama "Lema 3.2" no es el Lema 3.2 de BB.**
* El Lema 3.2 de BB (p. 52) dice que los conjuntos Θ de teorías que excluyen `P` forman una pregavilla sobre Ã.
* Lo que formalizan lemma_3_2_iff y decided_iff_lemma_3_2 (hoy `Graded.neg_step_iff` y `decided_iff_neg_step`) es el **paso clave de su prueba**, `π★¬P = ¬π★P`,
  leído en el modelo de imagen y preimagen.
* Escribir que "el Lema 3.2 falla" (`ToposIA/Graded.lean:20-23`) es injusto con el artículo.

*Corrección:* llamarlo "el paso de negación de la prueba del Lema 3.2", en los nombres o al menos en los
docstrings.

**H-17 (MENOR) Un lema de tres líneas presentado como el Teorema 2.1.** `invariantSets_eq_of_surjective` se anuncia
como "Thm 2.1, group case" (`ToposIA/Invariance.lean:92`) y no lo es. El caso de grupos de BB §2 está bien elegido,
pero el README debe decir que los stacks de BB §2–3 quedan fuera de alcance.

**H-18 (MENOR) Tono.** Conviene decir "imprecisiones de BB §1 y una lectura que las corrige" en lugar de "errores de
BB". Las correcciones son reales, pero en un seminario con la comunidad de BB el tono decide si se escuchan.

*Verificado contra el texto:*
* la orientación del fork (Γ̄ invierte `a′ → A★ → A ← a`) es fiel a BB §1.3;
* también lo es la descripción del producto en `A★` y en `A`.

## 7. El árbitro escéptico

> "Cada 'nuevo' es una promesa. ¿Cuál se sostiene?"

**H-19 (MAYOR) Novedades sobredeclaradas.**

| Afirmación | Problema |
|---|---|
| `QLL.approx`: "**new, with explicit rate**" (`ToposIA/QLL.lean:32`) | la cota max ≤ LSE ≤ max + log n/p es de libro, y la versión del código es más débil que esa (H-09) |
| "C–L also assume upward closure, which turns out not to be needed" (`ToposIA/Generation.lean:30`) | no se quitó una hipótesis: se cambió la definición de cerrado ("algún D ∈ 𝒥 por debajo") para absorber la cerradura hacia arriba. Equivale a aplicar C–L a 𝒥↑ (verificado en C–L, p. 133) |
| "Why this matters (C–L Cor III.3.2)" (`ToposIA/Generation.lean:35`) | nada de demostrabilidad está formalizado |

*Corrección:* cambiar cada "nuevo" por una afirmación exacta.

**H-20 (MAYOR) La revisión anterior no reportó sus metas incumplidas.**
* La meta de PLAN_REVISION era ≤ 3,500 líneas. Quedaron 4,115, y REVISION_LOG no lo marca como incumplido.
* La meta de testigos era "todos". Faltan testigos para las hipótesis de diferenciabilidad de `lemma_1_1` y
  `backprop`, y para `decided_invariant`.

*Corrección:* declararlo y añadir los testigos.

## 8. La editora y pedagoga del seminario

> "Hoy nadie aprende de esto sin el autor al lado."

**H-21 (CRÍTICO para el seminario) No hay material para humanos.** Faltan:
* temario y ejercicios;
* figuras de Γ̄;
* una tabla de notación;
* una guía de instalación para participantes (Mathlib ocupa varios GB);
* una demostración ejecutable. `fwd` y `run` son no computables; lo único que ejecuta una red es el oráculo en
  Python.

**H-22 (MAYOR) Los documentos son un palimpsesto.**
* ANALISIS.md acumula cuatro "revisiones hostiles" (§5, §5b, §5c, §5d).
* Su §6 se titula "Lo que **no** está demostrado" y enumera cuatro cosas **resueltas** (`ANALISIS.md:160-175`).
* PLAN.md (v2) está superado.
* Hay seis Markdown en la raíz y dos idiomas, sin una regla para usarlos.

*Corrección:* un README de una página, una GUÍA en el orden del seminario, y la historia archivada en
`docs/historia/`.

---

## Tabla de hallazgos

| ID | Severidad | Experto | Tema | Esfuerzo |
|---|---|---|---|---|
| H-02 | CRÍTICO | topos | relato "recuperado por pegado" | bajo |
| H-09 | CRÍTICO | ML | codificación QLL degenerada | medio |
| H-12 | CRÍTICO | información | "clase no trivial" sólo dice que H ≠ 0 | bajo |
| H-21 | CRÍTICO | pedagogía | no hay material para humanos | alto |
| H-01 | MAYOR | topos | el topos como contabilidad | medio |
| H-03 | MAYOR | topos | tercero excluido: por el poset, no por los datos | bajo |
| H-04 | MAYOR | Mathlib | imports viejos de `Learning` | bajo |
| H-05 | MAYOR | Mathlib | `Star` importa `Examples` | bajo |
| H-06 | MAYOR | Mathlib | enunciados ilegibles (`f w ε` ×161) | alto |
| H-07 | MAYOR | Mathlib | choques de nombres | medio |
| H-10 | MAYOR | ML | "decidir" es trivial con activaciones reales | medio |
| H-14 | MAYOR | lógica | "decidir" vs "decidible" | bajo |
| H-16 | MAYOR | BB | lo que se llama "Lema 3.2" | bajo |
| H-19 | MAYOR | árbitro | novedades sobredeclaradas | bajo |
| H-20 | MAYOR | árbitro | metas incumplidas sin reportar | bajo |
| H-22 | MAYOR | pedagogía | documentos palimpsesto | medio |
| H-08 | MENOR | Mathlib | docstring de `topos_ia`; pruebas opacas | bajo |
| H-11 | MENOR | ML | falta el adjunto de la retropropagación | medio |
| H-13 | MENOR | información | citar a Williams–Beer | bajo |
| H-15 | MENOR | lógica | la "booleana" de QLL en 0 | bajo |
| H-17 | MENOR | BB | "Thm 2.1" | bajo |
| H-18 | MENOR | BB | tono | bajo |

## Sondas reproducibles

`lake env lean scripts/AuditProbes.lean` compila tres hechos:

1. la tang de `xn` decide toda proposición (H-02);
2. la negación QLL de "y decide P" es verdadera en la semántica booleana para toda red, punto y proposición (H-09);
3. en cualquier poset con `x < y` falla el tercero excluido (H-03).

Cuando se corrijan los hallazgos, las sondas 1 y 3 pasan a ser teoremas de la biblioteca. La sonda 2 debe dejar de
compilar, y entonces se borra el archivo.

> **Hecho (S1–S2 de PLAN_SEMINARIO).** La sonda 1 es `XorNet.decided_tang` y la 3 es
> `DoubleNeg.notMem_sup_compl_Iic`. La sonda 2 dejó de valer con el arreglo de QLL (átomos desplazados): ahora
> `¬φ_y` es verdadera exactamente cuando `y` no decide `P` (`not_decided_iff_semB_neg`). El archivo de sondas se
> borró; queda en el commit `3b6498a`.

## Lo que esta auditoría no hizo

* **No volvió a correr V1–V10.** El código no cambió desde `2d59f0b`, que quedó en verde. Sí compiló las sondas y
  dos módulos modificados.
* **No cotejó todas las fuentes.** Quedaron sin cotejar Vigneaux y el Apéndice A de BB. Sí se cotejaron BB §1.3, el
  Lema 3.2 de BB, Flinkow Def 3.6–Thm 3.7 y C–L Thm III.1.5.
