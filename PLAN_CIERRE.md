# Plan de cierre, versión 2: terminar lo más que se pueda, con BB leído completo

Jorge Navani Bautista Serrano. 3 de diciembre de 2026. Sustituye a la versión 1
([docs/historia/PLAN_CIERRE_v1.md](docs/historia/PLAN_CIERRE_v1.md)), que se escribió antes de leer BB completo.
Las correcciones C1–C9 de esa versión están hechas.

**Meta.** Terminar todo lo que se pueda terminar, sin bajar la calidad actual:

1. que la biblioteca cubra todo lo que BB dicen sobre el funcionamiento de una red con datos (el capítulo 1, §2.1,
   §2.3, §3.1 y §3.3–3.4), con teoremas verificados;
2. que el resto de BB quede mapeado parte por parte ([docs/MAPA_BB.md](docs/MAPA_BB.md)), y que lo ya demostrado en
   el repositorio anterior se traiga con los estándares de éste, empezando por las erratas;
3. que las diez sesiones del seminario estén completas;
4. que todo quede publicado en GitHub.

## 1. Dónde estamos

| Pieza | Estado |
|---|---|
| Biblioteca `ToposIA` | 27 módulos, unas 5 000 líneas, 627 declaraciones congeladas. Sin `sorry` y con sólo los tres axiomas estándar; oráculo independiente en 400 redes; 63 mutantes, todos detectados. Tiene 10 de los 48 enunciados numerados de BB (4 enteros y 6 en casos particulares) y la parte de BB con datos (F3) |
| Biblioteca `BB` | el resto de BB, traído del repositorio anterior sin su historia: 39 módulos, unas 11 000 líneas, 1859 declaraciones congeladas. Una versión formal de cada uno de los 48 enunciados numerados, con sus erratas, hipótesis faltantes y versiones corregidas. Pasa las mismas verificaciones que el núcleo, salvo la mutación |
| Documentos | README, RELATO, GUÍA con las diez sesiones, NOTACION, INSTALAR, [MAPA_BB](docs/MAPA_BB.md) y, nuevo, [docs/bb](docs/bb/README.md): la lectura de BB de principio a fin, citando el Lean |
| Revisión | una revisión de todo el texto por especialidad ([historia/REVISION_EXPERTOS.md](docs/historia/REVISION_EXPERTOS.md)): ningún teorema falso; cinco afirmaciones mayores y trece menores corregidas en la prosa, un contraejemplo nuevo en Lean y la terminología al uso mexicano |
| Seminario | la sesión 1 está completa y **pendiente de tu aprobación**; las sesiones 2–10 sólo existen en la GUÍA |
| Lo pendiente | **en pausa**, por decisión del autor (3 de diciembre de 2026): las decisiones P6 y P7 y la aprobación de la sesión 1 (F1), las sesiones 2–10 (F4, F6), la versión pública (F7, F8) y el ensayo general (F10) |
| Publicación | respaldo privado en GitHub, [NavaniBautista/topos-ia](https://github.com/NavaniBautista/topos-ia) (F2). Nada es público todavía |

## 2. Lo que cambió al leer BB completo

| # | Hallazgo | Consecuencia |
|---|---|---|
| L1 | **La idea central de la biblioteca es de BB.** En §2.3 (p. 34) definen el *funcionamiento semántico*: un cociente de las actividades de cada capa con un mapa a teorías. Definen también una *información lógica cruda*: la proporción de las decisiones pedidas que la actividad predice. Es un esbozo, sin teoremas, y nuestros estados son ese cociente. El RELATO decía que los datos eran «el ingrediente nuevo» | **hecho**: corregido en el RELATO (§5, §6, §8), el README, la GUÍA (sesión 5) y la NOTACION. F3 formalizó la definición de BB (`theory`, `crudeInfo`) |
| L2 | BB ya dicen dónde vive el caso interesante: en sus experimentos, el cociente sale de neuronas que saturan en pocos valores (p. 34). Es nuestro régimen intermedio | el MAPA lo cita; la GUÍA 1.5 y la sesión 5 citarán la página |
| L3 | BB verificaron la coherencia entre la transmisión lógica y la neuronal «sólo aproximadamente, con alta probabilidad» (p. 58) | es la verdad graduada de la biblioteca; **hecho** en F3: la información cruda es la media de las verdades graduadas (`crudeInfo_eq`) |
| L4 | En el caso booleano, la información semántica de BB es la de Carnap y Bar-Hillel (p. 67) | F3: promediada sobre los datos, la información de Carnap y Bar-Hillel de lo que expresa una capa es la entropía de Shannon de sus estados. Lo comprobé por fuerza bruta en 3 000 casos al azar, sin fallas; **hecho** en F3: `mean_info_eq_entropy` |
| L5 | **Una imprecisión nueva.** BB notan que la doble diferencia (3.61) del contenido es 0 cuando `T′ ∧ ¬Q ≤ T`, y proponen el logaritmo para obtener una función estrictamente cóncava (pp. 67 y 130). No basta: si `¬Q ≤ T`, por ejemplo con `Q = ⊤`, condicionar no cambia ni `T` ni `T′`, y la doble diferencia es 0 para cualquier función. Así, ninguna función es estrictamente cóncava en ese sentido, y la distancia semántica de la p. 77 descansa en esa hipótesis. Sí vale la concavidad simple (3.62) | **hecho** en F3: `CBH.dd_of_compl_subset`, `CBH.not_strictConcave`, `CBH.dd_content_nonneg` |
| L6 | BB enumeran sus resultados principales (p. 5): los Thms 1.1–1.2, 2.1 y 2.2–2.3, la información semántica de §3.4–3.5 y el Thm 4.1. La biblioteca sólo tiene los del capítulo 1 y casos particulares del 2.1 | **hecho**: F5 y F9 trajeron lo ya demostrado a la biblioteca `BB`, y [docs/bb](docs/bb/README.md) dice resultado por resultado qué hay |

## 3. Definición de terminado

**v1.0, la versión pública:**

- [ ] Aprobaste la sesión 1: formato y contenido.
- [x] F3: la biblioteca tiene la parte de BB con datos, es decir §2.3, §3.1 y §3.3–3.4 en el modelo de datos y el
      Thm 2.1 en ese modelo. Los enunciados están congelados, citados en la GUÍA y contrastados con el oráculo.
- [ ] Las sesiones 2–10 están completas con el formato de la sesión 1. Si en P6 eliges fichas, bastan las sesiones
      2–4 completas y una ficha de una página para cada una de las sesiones 5–10.
- [x] F5: las erratas, las hipótesis faltantes y las versiones corregidas de los capítulos 2–5 y de los apéndices
      están en una biblioteca `BB` del mismo repositorio, cada una con su página.
- [x] El MAPA de BB está al día, y [docs/bb](docs/bb/README.md) lo cuenta de principio a fin.
- [ ] `verify.sh` está en verde en un clon limpio y con mutación, y la integración continua está en verde en GitHub.
- [ ] Hay `CITATION.cff`, todos los enlaces relativos funcionan, y no hay rutas de esta máquina ni archivos de
      terceros.

**v1.1:** las correcciones del ensayo general (F10). El resto del archivo (F9) ya está en la biblioteca `BB`.

Lo que no esté en estas listas no bloquea la publicación.

## 4. Fases

### F1. Tu revisión y tus decisiones (punto de control)

Lee [Seminario/Sesion01/NOTAS.md](Seminario/Sesion01/NOTAS.md), [docs/RELATO.md](docs/RELATO.md) y
[docs/MAPA_BB.md](docs/MAPA_BB.md). Si el formato de la sesión 1 te convence, las demás lo copian; si no, se corrige
aquí primero. En el mismo momento tomas las decisiones de la §5.

### F2. Respaldo privado en GitHub (minutos, con tu OK)

1. Si eliges el correo *noreply* (P4), reescribir el autor de los commits, con respaldo previo de `.git`.
2. `gh repo create <nombre> --private --source . --push`.
3. Ver la primera corrida de la integración continua y corregir lo que falle.

A partir de aquí, cada commit se sube al terminar su tarea. La máquina ya tuvo dos pantallazos azules por memoria,
así que el respaldo va primero.

### F3. BB con datos, en la biblioteca (yo; unas dos jornadas)

**Hecho** el 3 de diciembre de 2026: `ToposIA/SemanticFunctioning.lean` y `XorNet.decided_merge`. El texto que
lo lee junto con BB está en [docs/bb](docs/bb/README.md), capítulos 2 y 3.

Un módulo nuevo, `ToposIA/SemanticFunctioning.lean`, y añadidos pequeños a los que ya hay. Cada bloque lleva su enunciado con
la página de BB en el docstring, su registro en `docs/historia/CAMBIOS_DE_ENUNCIADOS.md`, su sección en la GUÍA, su
fila en NOTACION, una comprobación en el oráculo o en un laboratorio cuando hay números, y mutantes para cada
definición nueva. `Γ.topos_ia` gana las cláusulas que lo merezcan.

| Bloque | BB | Qué se demuestra |
|---|---|---|
| F3.1 Funcionamiento semántico | §2.3, p. 34; (3.24), p. 57 | La teoría que expresa un punto en una muestra: las proposiciones de su álgebra decidida que son verdaderas en esa muestra, el ultrafiltro que genera su estado. Todo lo que afirma es verdadero. Los lenguajes crecen hacia arriba, y la coherencia (3.24) es exacta: lo que expresa un punto de abajo es lo que expresa uno de arriba, restringido a su lenguaje |
| F3.2 Información lógica cruda | p. 34 | Su media es exactamente la media de las verdades graduadas de las decisiones pedidas. Crece hacia arriba y vale 1 si y sólo si el punto decide todas, cuando la ley carga todas las muestras |
| F3.3 Variedades del gato | (3.1)–(3.4), pp. 45–46; pp. 58–59 | La variedad de una proposición de salida la decide todo punto de arriba de la salida: es el acuerdo que BB llaman semántica. En `xn`, a «`d xor n`» la deciden la fusión y la tang, pero no las entradas por separado |
| F3.4 Carnap y Bar-Hillel | (3.59)–(3.64), pp. 66–68 | El condicionamiento booleano `T ∪ Qᶜ`, la concavidad del contenido y de su logaritmo (3.62) y la imprecisión de la concavidad estricta (L5). Y el puente con Shannon: promediada sobre los datos, la información de Carnap y Bar-Hillel de la teoría que expresa un punto es la entropía de sus estados, así que crece hacia arriba |
| F3.5 El Thm 2.1 en el modelo de datos | p. 31 y (2.30); def. 3.1, Props 3.1–3.2, Thm 3.1 y (3.16), pp. 53–55 | Entre actividades realizadas, la restricción es sobreyectiva, así que `λ ∘ τ′ = Id` vale siempre; `τ′ ∘ λ` es la saturación; una proposición sobre los datos viaja sin pérdida si y sólo si se decide. El condicionamiento es una acción que preserva lo excluido. La identidad de las pruebas del Thm 3.1 y del Lema 3.4 vale siempre (`sat_cond`); la naturalidad (3.16) vale si y sólo si `Q` está decidida en `x` (`cond_natural_iff`), porque necesita `π_★π^★Q = Q` y no sólo (2.30) |

Antes de escribir cada bloque, lo explico en lenguaje llano. Si la explicación expone algo impreciso, se corrige en
Lean, en la documentación y en git, como en la revisión humana.

### F4. Sesiones 2–4 completas (yo; una jornada por sesión)

| Sesión | Pregunta | Demostración en vivo | Ejercicios, con soluciones verificadas | Lectura |
|---|---|---|---|---|
| 2 | ¿Por qué hace falta cirugía? Del grafo al sitio | `ofEdges`; el Γ̄ y el orden X de `res`, calculados con `decide`; los contraejemplos de `Errata` | las cubiertas y los puntos maximales y minimales de `xn` y `res`; qué capas son puntas; que una lista de aristas sea acíclica | BB §1.3–1.5 |
| 3 | ¿Qué es el topos de una red? | los valores de verdad como conjuntos inferiores (`truthEquiv`); un poset de tres puntos; la topología generada por los forks | los valores de verdad de un poset pequeño; su negación; el tercero excluido falla | BB §1.5; Caramello y Lafforgue, III.1 |
| 4 | ¿Qué hace la red en cada punto? | los pasos locales de `xn`; la sección global es el paso hacia adelante; la red `tn` | un paso local a mano; la tang queda determinada por sus puntas; otra red en la que la tang no es el límite | BB §1.3 |

Cada sesión lleva notas de 5 a 8 páginas con el formato de la sesión 1, un `Demo.lean`, y `Ejercicios.lean` y
`Soluciones.lean` emparejados. `scripts/check_seminar.py` las verifica sin cambios.

### F5. Las erratas del archivo (yo; una jornada, después de medir)

**Hecho** el 3 de diciembre de 2026, junto con F9: todo el archivo está en la biblioteca `BB`. Medido: compilar un
módulo de `BB` toma hasta 20 s y hasta 7.6 GB de memoria, así que `build.sh` los compila uno por uno. En lugar de
`docs/FIDELIDAD.md`, la fidelidad está en [docs/bb](docs/bb/README.md): una tabla por capítulo con el enunciado de
BB, su página, su estado y su nombre en Lean, y los nombres y los enunciados citados los comprueban
`check_names.py` y `check_docs.py`.

1. **Medir primero.** Compilar los módulos del archivo con los linters de esta biblioteca y contar los avisos, el
   tiempo y la memoria, con `nice` y sin compilaciones simultáneas. El plan de F5 y F9 se ajusta a esa medición.
2. **La biblioteca `BB`.** Una biblioteca de Lean aparte, en este mismo repositorio, con los nombres `BB.*` y un
   archivo por capítulo o apéndice. Lleva el encabezado GPL, docstrings con la página y la verificación de siempre:
   congelado de enunciados, auditoría de axiomas, `leanchecker` y nombres. No lleva mutación, porque casi todo son
   contraejemplos.
3. **Qué se trae.** Las 10 erratas (X) que todavía no están en esta biblioteca, las 9 hipótesis faltantes (G), las
   2 versiones corregidas (C) y la observación crítica sobre §3.4 (K). Cada enunciado se vuelve a comparar con la
   página impresa de BB antes de entrar. Hace falta: al cotejar el MAPA encontré que el índice del archivo pone la
   Prop C.2 en la p. 127, cuando está en la 128, y que llama «§3.5» a una observación sobre la Prop 3.5.
4. **`docs/FIDELIDAD.md`.** Una fila por entrada, con el enunciado de BB, su página, su letra y su nombre en Lean.
   Lo genera un script, que `verify.sh` comprueba.

### F6. Sesiones 5–10 completas (yo; una jornada por sesión)

Con el mismo formato y en el orden del propio BB:

| Sesión | Pregunta | BB | Biblioteca |
|---|---|---|---|
| 5 | ¿Qué sabe una capa? | §2.3: funcionamiento semántico e información cruda | `Data`, `Logic`, `Semantic` |
| 6 | ¿Qué lógica usa la red? | la advertencia de la p. 18; Lema 2.4, Thm 2.1 y Lema 3.2 en el modelo de datos | `Internal`, `DoubleNeg`, `Graded`, `Semantic` |
| 7 | ¿Cuánto sabe? | §3.4: Carnap y Bar-Hillel; la entropía como cociclo (Baudot y Bennequin; Vigneaux) | `Entropy` … `Bridge`, `Semantic` |
| 8 | ¿Qué cambia una simetría? | §2.1 | `Invariance`, `Symmetry` |
| 9 | ¿Cómo se aprende a decidir? | el Lema 1.1; el aprendizaje semántico (p. 35) | `Backprop`, `Trainable`, `QLL`, `Learning` |
| 10 | ¿Qué falta? | el MAPA; las erratas; la conjetura abierta del apéndice D; §3.5 | `BB` |

### F7. Preparar la versión pública (yo; media jornada)

1. `CITATION.cff` con tu nombre y la licencia.
2. Un comprobador de enlaces relativos para todos los `.md`, que se agrega a `verify.sh`.
3. Clon limpio, `verify.sh` con mutación, y medir las descargas, que INSTALAR todavía marca como «no medido».
4. Revisar que no haya rutas de esta máquina, correos ni archivos de terceros.

### F8. Hacerlo público: v1.0 (tu OK)

Hacer público el repositorio, poner el tag v1.0 y publicar un *release* con un párrafo del RELATO.

### F9. El resto del archivo: v1.1 (yo; según P5)

**Hecho** el 3 de diciembre de 2026, con P5 = (c): los cinco bloques están en la biblioteca `BB`.

Igual que F5: medir, traer, comparar con la página y registrar en FIDELIDAD. Los tamaños son las líneas de los
módulos del archivo donde están las entradas de cada bloque, medidas a partir de su índice; algunos módulos se
comparten entre bloques.

| Bloque | Qué | Entradas | Líneas en el archivo |
|---|---|---|---|
| F9.1 | el Thm 2.1 en pilas (fibraciones y grupoides), los Lemas 2.1–2.4, las Props 2.1–2.2 y la def. 2.1 derivada | 28 | unas 1 200 |
| F9.2 | el Thm 2.2 y su corolario, los Lemas 2.5–2.8 y la Prop 2.3 | 14 | unas 1 200 |
| F9.3 | §3.1 y §3.3–3.5 en sus modelos: los Lemas 3.1–3.6, las Props 3.3–3.8 y el Thm 3.1 | 45 | unas 2 200 |
| F9.4 | el Thm 4.1 en parte, la cúspide y las trenzas; los apéndices A–E | 63 | unas 800 del capítulo 4 y unas 3 000 de los apéndices |
| F9.5 | el Thm 2.3 con grupoides, el bloque más grande | 47 | unas 4 100 |

### F10. Ensayo general (tú, con alguien)

Instalar desde cero en otra máquina siguiendo INSTALAR y dar la sesión 1 a un colega, o a ti mismo con cronómetro.
Cada fricción se anota y se corrige; el resultado entra en v1.1.

## 5. Tus decisiones, en F1

| # | Decisión | Opciones | Recomendación |
|---|---|---|---|
| P1 | Dónde | tu cuenta de GitHub (`gh` ya tiene una sesión abierta) / una organización | **decidido**: tu cuenta, github.com/NavaniBautista |
| P2 | Nombre | `topos-ia`, `topos-ia-core`, otro | **decidido**: `topos-ia` |
| P3 | Visibilidad | privado primero, público al terminar / público ya | **decidido**: privado primero |
| P4 | Correo de los commits | dejar `nav@localhost` / reescribirlos con tu correo *noreply* de GitHub | **decidido**: dejar `nav@localhost`. Mientras el repositorio sea privado, se puede reescribir después con un push forzado |
| P5 | Cuánto del archivo se trae | (a) sólo las erratas (F5) / (b) además F9.1–F9.4 / (c) todo, con el Thm 2.3 (F9.5) | **decidido**: (c), todo. Hecho |
| P6 | Sesiones 5–10 | kits completos / fichas de una página, con los kits escritos durante el seminario | kits completos, para que nadie dependa del autor |
| P7 | El repositorio anterior | no publicarlo / publicarlo aparte, después de limpiar su historia | no publicarlo: lo útil se trae en F5 y F9, y su historia contiene PDFs de terceros |

## 6. Lo que no haremos

* Matemáticas que BB no proponen, como la mitad difícil de Vigneaux o un Ω infinito: son proyectos de la sesión 10.
* Formalizar §3.5, el capítulo 5 o los *Ansätze* del ejemplo de Carnap y Bar-Hillel: son conjeturas y programas,
  no enunciados.
* Más herramientas de verificación, salvo el comprobador de enlaces, o que algo falle.
* Una traducción al inglés: después de la primera ronda del seminario.
* Diapositivas: las notas en Markdown y Lean en vivo bastan.

## 7. Riesgos

| Riesgo | Mitigación |
|---|---|
| Inestabilidad de la RAM (dos pantallazos azules) | el respaldo en GitHub desde F2; un commit por tarea; compilar con `nice` y sin compilaciones simultáneas; medir la memoria en F5 antes de crecer |
| Que el archivo no pase los linters de esta biblioteca | F5 mide primero; si la deuda es grande, se traen primero los enunciados más cortos |
| Traer enunciados que no dicen lo que BB dicen | cada uno se compara con la página impresa antes de entrar, y [docs/bb](docs/bb/README.md) lo deja auditable |
| La integración continua nunca ha corrido en GitHub | se prueba en privado en F2, antes de que nadie lo vea |
| Que crezca el alcance | la definición de terminado (§3) es el criterio de parada; F9 no bloquea la v1.0 |

## 8. Orden y esfuerzo

Los esfuerzos son estimaciones. Los de F5 y F9 se ajustan con la medición de F5.

| Fase | Quién | Esfuerzo |
|---|---|---|
| F1 | tú | tres lecturas y siete decisiones |
| F2 | yo, con tu OK | minutos; hecho. Falta revisar la primera corrida de la integración continua |
| F3 | yo | dos jornadas; hecho |
| F4 | yo | tres jornadas |
| F5 | yo | una jornada; hecho |
| F6 | yo | seis jornadas, o una si eliges fichas |
| F7 | yo | media jornada |
| F8 | tú decides, yo ejecuto | minutos |
| F9 | yo | con (b), unas cuatro jornadas; F9.5 añade unas dos. Hecho, con (c) |
| F10 | tú y un colega | una tarde |

Tus puntos de control: F1 (P6, P7 y la sesión 1) y F8. P1–P5 ya están decididos.
