(() => {
  "use strict";

  const TRACKS = [
    {
      title: "Midnight Aurora (Spatial 3D)",
      artist: "Anirudh Ravichander · Studio FLAC",
      accent: "#f2b872",
      accent2: "#f06543",
      artBg: "linear-gradient(135deg, #230c18, #f06543, #f2b872)",
      bpm: 118,
      rootHz: 220,
      lyrics: [
        "Floating over liquid glass skies tonight",
        "Every bassline paints a warm coral tide",
        "Spatial reflections drifting overhead in 3D",
        "Zero jitter, pure 120 Hz velvet motion",
      ],
    },
    {
      title: "Crystal Horizon",
      artist: "Ilaiyaraaja · Pure Studio Remaster",
      accent: "#5ba4ff",
      accent2: "#7b5cff",
      artBg: "linear-gradient(135deg, #0e1f3a, #0a84ff, #7b5cff)",
      bpm: 104,
      rootHz: 246.94,
      lyrics: [
        "Sapphire refractions across frosted glass",
        "Strings widen through binaural ear space",
        "Clean 48 kHz SoXR air above the vocal",
        "Hold the horizon as the light reverses",
      ],
    },
    {
      title: "Emerald Tide (FLAC)",
      artist: "A.R. Rahman · OxygenCloud Session",
      accent: "#16c47f",
      accent2: "#56f0b8",
      artBg: "linear-gradient(135deg, #0b2820, #16c47f, #73fbd3)",
      bpm: 126,
      rootHz: 196.0,
      lyrics: [
        "Sub-harmonics rolling under velvet synth",
        "Every room wall opens to Arena Hall",
        "Synced LRC cues locked to millisecond time",
        "Streaming cleanly over LAN at 24-bit depth",
      ],
    },
    {
      title: "Velvet Pulse (Atmos)",
      artist: "Yuvan Shankar Raja · Night Drive Mix",
      accent: "#ff5c98",
      accent2: "#ff9f0a",
      artBg: "linear-gradient(135deg, #2b0d1f, #ff2d78, #ff9f0a)",
      bpm: 132,
      rootHz: 174.61,
      lyrics: [
        "Phonk 808 curve sculpting the low end",
        "Neon rose mist rising behind every beat",
        "6-state Material cursor glides over controls",
        "Built free and open for every Linux desktop",
      ],
    },
  ];

  const EQ_PRESETS = {
    "Flat":         [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    "Bass Boost":   [6, 5, 4, 2, 0, 0, 0, 0, 0, 0],
    "Phonk / 808":  [7, 6, 4, 1, -1, 0, 2, 3, 2, 1],
    "Late Night":   [3, 2, 1, 0, 0, 1, 1, 0, -2, -3],
    "Treble Boost": [0, 0, 0, 0, 0, 1, 2, 4, 5, 6],
    "Vocal":        [-2, -2, -1, 1, 3, 4, 3, 1, 0, -1],
    "Rock":         [4, 3, 2, -1, -2, -1, 2, 3, 4, 4],
    "Pop":          [-1, 1, 3, 4, 3, 0, -1, -1, 1, 2],
    "Electronic":   [5, 4, 1, 0, -2, 2, 1, 2, 4, 5],
    "Acoustic":     [3, 3, 2, 1, 2, 2, 3, 3, 2, 1],
  };

  const EQ_BANDS = [31, 62, 125, 250, 500, 1000, 2000, 4000, 8000, 16000];

  const ATMOS_LABELS = {
    music: "DOLBY ATMOS · MUSIC 3D",
    headphone: "DOLBY ATMOS · BINAURAL HRTF",
    cinema: "DOLBY ATMOS · CINEMA DOME",
    live: "DOLBY ATMOS · ARENA HALL",
    off: "STEREO · BYPASSED",
  };

  const AI_LABELS = {
    studio: "AI: STUDIO MASTER",
    vocal: "AI: VOCAL CLARITY",
    bass: "AI: DEEP PUNCH",
    hires: "AI: HI-RES 48K SOXR",
    off: "AI: BIT-PERFECT OFF",
  };

  const state = {
    trackIdx: 0,
    playing: true,
    progress: 0.33,
    durationSec: 222,
    vizStyle: "aurora",
    vizColor: "sync",
    atmos: "music",
    ai: "studio",
    eq: "Phonk / 808",
    cursorFx: false,
    audioOn: false,
    phase: 1.4,
    waveAmp: 1.0,
    bands: new Float32Array(72),
    peaks: new Float32Array(72),
  };

  const root = document.documentElement;
  const vizCanvas = document.getElementById("vizCanvas");
  const vctx = vizCanvas.getContext("2d");
  const wavyCanvas = document.getElementById("wavyBarCanvas");
  const wctx = wavyCanvas.getContext("2d");
  const stageShell = document.getElementById("playerStageShell");
  const morphCursor = document.getElementById("morphCursor");

  // Web Audio lightweight synthesizer routed through real 10-band Biquad EQ
  let audioCtx = null;
  let masterGain = null;
  let eqNodes = [];
  let panNode = null;
  let padOscs = [];
  let beatTimer = 0;

  function ensureAudioGraph() {
    if (audioCtx) return;
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return;
    audioCtx = new AC();
    masterGain = audioCtx.createGain();
    masterGain.gain.value = 0.0;

    let prev = null;
    eqNodes = EQ_BANDS.map((freq, idx) => {
      const f = audioCtx.createBiquadFilter();
      f.type = idx === 0 ? "lowshelf" : idx === EQ_BANDS.length - 1 ? "highshelf" : "peaking";
      f.frequency.value = freq;
      f.Q.value = 1.1;
      if (prev) prev.connect(f);
      prev = f;
      return f;
    });

    panNode = audioCtx.createStereoPanner ? audioCtx.createStereoPanner() : null;
    if (panNode) {
      prev.connect(panNode);
      panNode.connect(masterGain);
    } else {
      prev.connect(masterGain);
    }
    masterGain.connect(audioCtx.destination);

    // Warm chord voices
    const baseFreq = TRACKS[state.trackIdx].rootHz;
    [1, 1.25, 1.5].forEach((mult, idx) => {
      const osc = audioCtx.createOscillator();
      const g = audioCtx.createGain();
      osc.type = idx === 0 ? "triangle" : "sine";
      osc.frequency.value = baseFreq * mult * 0.5;
      g.gain.value = idx === 0 ? 0.14 : 0.06;
      osc.connect(g);
      g.connect(eqNodes[0]);
      osc.start();
      padOscs.push({ osc, mult });
    });
    syncAudioParams();
  }

  function syncAudioParams() {
    if (!audioCtx || !masterGain) return;
    const t = TRACKS[state.trackIdx];
    const gains = EQ_PRESETS[state.eq] || EQ_PRESETS.Flat;
    const aiBoost = state.ai === "bass" ? 2.5 : state.ai === "hires" ? 1.5 : state.ai === "studio" ? 1.0 : 0;
    eqNodes.forEach((node, idx) => {
      const extra = idx <= 2 ? aiBoost : idx >= 7 && state.ai === "hires" ? 2.0 : 0;
      node.gain.setTargetAtTime(gains[idx] + extra, audioCtx.currentTime, 0.06);
    });
    padOscs.forEach(({ osc, mult }) => {
      osc.frequency.setTargetAtTime(t.rootHz * mult * 0.5, audioCtx.currentTime, 0.12);
    });
    const vol = state.audioOn && state.playing ? 0.18 : 0.0;
    masterGain.gain.setTargetAtTime(vol, audioCtx.currentTime, 0.08);
  }

  function hexToRgb(hex) {
    const clean = hex.replace("#", "");
    const n = parseInt(clean, 16);
    return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
  }

  function formatTime(sec) {
    const s = Math.max(0, Math.floor(sec));
    return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`;
  }

  function applyTrack(idx) {
    state.trackIdx = ((idx % TRACKS.length) + TRACKS.length) % TRACKS.length;
    const t = TRACKS[state.trackIdx];
    root.style.setProperty("--accent", t.accent);
    root.style.setProperty("--accent-2", t.accent2);
    const [r, g, b] = hexToRgb(t.accent);
    root.style.setProperty("--glow", `rgba(${r}, ${g}, ${b}, 0.25)`);

    document.getElementById("trackTitle").textContent = t.title;
    document.getElementById("trackArtist").textContent = t.artist;
    document.getElementById("vinylArt").style.background = t.artBg;
    document.querySelectorAll(".track-chip").forEach((el) => {
      el.classList.toggle("is-active", Number(el.dataset.track) === state.trackIdx);
    });
    t.lyrics.forEach((line, i) => {
      const el = document.getElementById(`lyric${i}`);
      if (el) el.textContent = line;
    });
    syncAudioParams();
  }

  function updateDspReadout() {
    document.getElementById("pillAtmos").textContent = ATMOS_LABELS[state.atmos];
    document.getElementById("pillAi").textContent = AI_LABELS[state.ai];
    const parts = [
      "24-bit · 48 kHz",
      state.atmos === "off" ? "Stereo" : `Atmos (${state.atmos})`,
      state.ai === "off" ? "Bit-Perfect" : `AI ${state.ai}`,
      `EQ: ${state.eq}`,
    ];
    document.getElementById("activeDspReadout").textContent = parts.join(" · ");
    syncAudioParams();
  }

  // Color helpers for canvas visualizer modes
  function barColor(i, total, alpha, accentRgb, accent2Rgb) {
    const isLight = root.getAttribute("data-theme") === "light";
    if (state.vizColor === "mono") {
      const v = isLight ? 24 : 246;
      return `rgba(${v}, ${v}, ${v}, ${alpha})`;
    }
    if (state.vizColor === "rainbow") {
      const hue = Math.round(((i / Math.max(1, total)) * 310 + state.phase * 18) % 360);
      return `hsla(${hue}, 86%, ${isLight ? 48 : 66}%, ${alpha})`;
    }
    const u = i / Math.max(1, total - 1);
    const c1 = state.vizColor === "accent" ? accentRgb : accentRgb;
    const c2 = state.vizColor === "accent" ? accentRgb : accent2Rgb;
    const r = Math.round(c1[0] + (c2[0] - c1[0]) * u);
    const g = Math.round(c1[1] + (c2[1] - c1[1]) * u);
    const b = Math.round(c1[2] + (c2[2] - c1[2]) * u);
    return `rgba(${r}, ${g}, ${b}, ${alpha})`;
  }

  function renderWavyBar() {
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const cssW = wavyCanvas.clientWidth || 260;
    const cssH = wavyCanvas.clientHeight || 28;
    if (wavyCanvas.width !== Math.round(cssW * dpr) || wavyCanvas.height !== Math.round(cssH * dpr)) {
      wavyCanvas.width = Math.round(cssW * dpr);
      wavyCanvas.height = Math.round(cssH * dpr);
    }
    wctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    wctx.clearRect(0, 0, cssW, cssH);

    const t = TRACKS[state.trackIdx];
    const [ar, ag, ab] = hexToRgb(t.accent);
    const cy = cssH * 0.5;
    const pad = 8;
    const trackW = Math.max(20, cssW - pad * 2);
    const splitX = pad + trackW * state.progress;
    const isLight = root.getAttribute("data-theme") === "light";

    // Inactive trailing line
    wctx.strokeStyle = isLight ? "rgba(24, 38, 66, 0.22)" : "rgba(255, 255, 255, 0.22)";
    wctx.lineWidth = 3;
    wctx.lineCap = "round";
    wctx.beginPath();
    wctx.moveTo(splitX, cy);
    wctx.lineTo(cssW - pad, cy);
    wctx.stroke();

    // Active wavy path
    const amp = 4.2 * state.waveAmp;
    wctx.strokeStyle = `rgb(${ar}, ${ag}, ${ab})`;
    wctx.lineWidth = 3.2;
    wctx.beginPath();
    const steps = 64;
    for (let s = 0; s <= steps; s++) {
      const u = s / steps;
      const x = pad + (splitX - pad) * u;
      const env = Math.sin(u * Math.PI);
      const y = cy + Math.sin(u * 26 - state.phase * 2.2) * amp * Math.min(1, env * 2.4 + 0.35);
      if (s === 0) wctx.moveTo(x, y);
      else wctx.lineTo(x, y);
    }
    wctx.stroke();

    // Playhead vertical glass needle
    wctx.fillStyle = `rgb(${ar}, ${ag}, ${ab})`;
    wctx.beginPath();
    wctx.roundRect(splitX - 2, cy - 8, 4, 16, 2);
    wctx.fill();
  }

  let lastTs = performance.now();
  function animate(now) {
    const dt = Math.min(0.05, Math.max(0.001, (now - lastTs) / 1000));
    lastTs = now;

    const trk = TRACKS[state.trackIdx];
    const [r1, g1, b1] = hexToRgb(trk.accent);
    const [r2, g2, b2] = hexToRgb(trk.accent2);

    if (state.playing) {
      const spd = state.atmos === "live" ? 1.15 : 1.0;
      state.phase += dt * (2.2 * spd);
      state.progress = (state.progress + (dt * 0.45) / state.durationSec * 8) % 1;
      state.waveAmp += (1.0 - state.waveAmp) * Math.min(1, dt * 8);
      if (panNode && state.atmos !== "off" && audioCtx) {
        const panAmt = state.atmos === "cinema" ? 0.32 : state.atmos === "headphone" ? 0.45 : 0.22;
        panNode.pan.setValueAtTime(Math.sin(state.phase * 0.7) * panAmt, audioCtx.currentTime);
      }
      beatTimer += dt;
      if (beatTimer > 1.8) {
        beatTimer = 0;
        const stepIdx = Math.floor(state.progress * 100) % 4;
        document.querySelectorAll(".lyric-line").forEach((el, idx) => {
          el.classList.remove("active", "past", "upcoming");
          el.classList.add(idx === stepIdx ? "active" : idx < stepIdx ? "past" : "upcoming");
        });
      }
    } else {
      state.phase += dt * 0.14;
      state.waveAmp += (0.0 - state.waveAmp) * Math.min(1, dt * 10);
    }

    document.getElementById("timeElapsed").textContent = formatTime(state.progress * state.durationSec);

    // Update 72 spectrum bands shaped by EQ + AI preset
    const eqGains = EQ_PRESETS[state.eq] || EQ_PRESETS.Flat;
    const n = state.bands.length;
    for (let i = 0; i < n; i++) {
      const u = i / (n - 1);
      const eqIdx = Math.min(9, Math.floor(u * 10));
      const eqBoost = 1 + (eqGains[eqIdx] || 0) * 0.045;
      const aiFactor = state.ai === "bass" && u < 0.3 ? 1.24 : state.ai === "hires" ? 1.1 : state.ai === "off" ? 0.92 : 1.05;
      let target = 0.04;
      if (state.playing) {
        const beat = 0.5 + 0.5 * Math.sin(state.phase * (trk.bpm / 45));
        const subBell = 0.76 * Math.exp(-Math.pow((u - 0.15) / 0.16, 2)) * (0.72 + 0.48 * beat);
        const midBell = 0.62 * Math.exp(-Math.pow((u - 0.46) / 0.20, 2)) * (0.7 + 0.3 * Math.sin(state.phase * 1.4 + u * 8));
        const airBell = 0.44 * Math.exp(-Math.pow((u - 0.78) / 0.18, 2)) * (0.65 + 0.35 * Math.cos(state.phase * 1.9 + u * 11));
        target = Math.min(0.96, (subBell + midBell + airBell + 0.12) * eqBoost * aiFactor);
      }
      state.bands[i] += (target - state.bands[i]) * Math.min(1, dt * (state.playing ? 12 : 8));
      state.peaks[i] = Math.max(state.bands[i], state.peaks[i] - dt * 0.28);
    }

    // Draw Canvas Visualizer
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const w = vizCanvas.clientWidth || 900;
    const h = vizCanvas.clientHeight || 420;
    if (vizCanvas.width !== Math.round(w * dpr) || vizCanvas.height !== Math.round(h * dpr)) {
      vizCanvas.width = Math.round(w * dpr);
      vizCanvas.height = Math.round(h * dpr);
    }
    vctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    vctx.clearRect(0, 0, w, h);

    // Subtle atmospheric radial backdrop bloom
    const bloom = vctx.createRadialGradient(w * 0.72, h * 0.66, 20, w * 0.72, h * 0.66, w * 0.52);
    bloom.addColorStop(0, `rgba(${r1}, ${g1}, ${b1}, ${state.playing ? 0.26 : 0.12})`);
    bloom.addColorStop(1, `rgba(${r2}, ${g2}, ${b2}, 0)`);
    vctx.fillStyle = bloom;
    vctx.fillRect(0, 0, w, h);

    const baseBottom = h;
    if (state.vizStyle === "aurora") {
      // Feathered multi-plume optical mist layers
      for (let layer = 0; layer < 3; layer++) {
        vctx.beginPath();
        vctx.moveTo(0, baseBottom);
        const maxH = h * (0.36 - layer * 0.06);
        const spd = layer % 2 === 0 ? -0.45 : 0.62;
        for (let i = 0; i < n; i++) {
          const x = (i / (n - 1)) * w;
          const sway = 0.78 + 0.22 * Math.sin((i / n) * Math.PI * (2.2 + layer * 0.7) + state.phase * spd);
          const y = baseBottom - state.bands[i] * maxH * sway - 16;
          if (i === 0) vctx.lineTo(x, y);
          else {
            const px = ((i - 1) / (n - 1)) * w;
            const py = baseBottom - state.bands[i - 1] * maxH * sway - 16;
            vctx.quadraticCurveTo(px, py, (px + x) * 0.5, (py + y) * 0.5);
          }
        }
        vctx.lineTo(w, baseBottom);
        vctx.closePath();
        const gr = vctx.createLinearGradient(0, baseBottom - maxH - 24, 0, baseBottom);
        gr.addColorStop(0, barColor(layer * 20, n, layer === 1 ? 0.34 : 0.24, [r1, g1, b1], [r2, g2, b2]));
        gr.addColorStop(1, barColor(layer * 20, n, 0.06, [r1, g1, b1], [r2, g2, b2]));
        vctx.fillStyle = gr;
        vctx.fill();
      }
    } else if (state.vizStyle === "wave") {
      for (let layer = 0; layer < 2; layer++) {
        vctx.beginPath();
        for (let i = 0; i < n; i++) {
          const x = (i / (n - 1)) * w;
          const y = baseBottom - 14 - state.bands[i] * h * (0.34 - layer * 0.09);
          if (i === 0) vctx.moveTo(x, y);
          else vctx.lineTo(x, y);
        }
        vctx.strokeStyle = barColor(layer * 30, n, layer === 0 ? 0.85 : 0.45, [r1, g1, b1], [r2, g2, b2]);
        vctx.lineWidth = layer === 0 ? 3.5 : 2;
        vctx.stroke();
      }
    } else if (state.vizStyle === "peaks" || state.vizStyle === "bars") {
      const slot = w / n;
      const bw = Math.max(3, slot * 0.58);
      for (let i = 0; i < n; i++) {
        const bh = Math.max(4, state.bands[i] * h * 0.38);
        const x = i * slot + (slot - bw) * 0.5;
        vctx.fillStyle = barColor(i, n, 0.78, [r1, g1, b1], [r2, g2, b2]);
        vctx.beginPath();
        vctx.roundRect(x, baseBottom - bh, bw, bh, bw * 0.48);
        vctx.fill();

        if (state.vizStyle === "peaks") {
          const py = baseBottom - Math.max(8, state.peaks[i] * h * 0.38 + 6);
          vctx.fillStyle = barColor(i, n, 0.96, [r1, g1, b1], [r2, g2, b2]);
          vctx.beginPath();
          vctx.roundRect(x, py - 3, bw, 3, 1.5);
          vctx.fill();
        }
      }
    } else if (state.vizStyle === "dots") {
      for (let i = 0; i < n; i += 2) {
        const x = (i / (n - 1)) * w;
        const y = baseBottom - 18 - state.bands[i] * h * 0.38;
        const rad = 2.5 + state.bands[i] * 5.2;
        vctx.fillStyle = barColor(i, n, 0.88, [r1, g1, b1], [r2, g2, b2]);
        vctx.beginPath();
        vctx.arc(x, y, rad, 0, Math.PI * 2);
        vctx.fill();
      }
    }

    renderWavyBar();
    requestAnimationFrame(animate);
  }

  // Controls Wiring
  document.getElementById("themeToggle").addEventListener("click", () => {
    const next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
    root.setAttribute("data-theme", next);
  });

  document.addEventListener("keydown", (e) => {
    if (e.ctrlKey && e.key.toLowerCase() === "t") {
      e.preventDefault();
      const next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
      root.setAttribute("data-theme", next);
    }
  });

  document.querySelectorAll(".track-chip").forEach((btn) => {
    btn.addEventListener("click", () => applyTrack(Number(btn.dataset.track)));
  });

  document.getElementById("btnPrev").addEventListener("click", () => applyTrack(state.trackIdx - 1));
  document.getElementById("btnNext").addEventListener("click", () => applyTrack(state.trackIdx + 1));

  const btnPlay = document.getElementById("btnPlay");
  btnPlay.addEventListener("click", () => {
    state.playing = !state.playing;
    btnPlay.textContent = state.playing ? "❚❚" : "▶";
    syncAudioParams();
  });

  wavyCanvas.addEventListener("click", (e) => {
    const rect = wavyCanvas.getBoundingClientRect();
    state.progress = Math.max(0.02, Math.min(0.98, (e.clientX - rect.left) / Math.max(1, rect.width)));
  });

  document.querySelectorAll("#vizStyleGroup .chip").forEach((chip) => {
    chip.addEventListener("click", () => {
      state.vizStyle = chip.dataset.style;
      document.querySelectorAll("#vizStyleGroup .chip").forEach((c) => c.classList.toggle("is-active", c === chip));
    });
  });

  document.querySelectorAll("#vizColorGroup .chip").forEach((chip) => {
    chip.addEventListener("click", () => {
      state.vizColor = chip.dataset.color;
      document.querySelectorAll("#vizColorGroup .chip").forEach((c) => c.classList.toggle("is-active", c === chip));
    });
  });

  document.getElementById("atmosSelect").addEventListener("change", (e) => {
    state.atmos = e.target.value;
    updateDspReadout();
  });

  document.getElementById("aiSelect").addEventListener("change", (e) => {
    state.ai = e.target.value;
    updateDspReadout();
  });

  document.getElementById("eqSelect").addEventListener("change", (e) => {
    state.eq = e.target.value;
    updateDspReadout();
  });

  // 6-State M3 Morph Cursor Preview inside player sandbox
  const cursorBtn = document.getElementById("cursorFxBtn");
  cursorBtn.addEventListener("click", () => {
    state.cursorFx = !state.cursorFx;
    stageShell.classList.toggle("custom-cursor", state.cursorFx);
    cursorBtn.classList.toggle("is-on", state.cursorFx);
    cursorBtn.textContent = `6-State Cursor: ${state.cursorFx ? "On" : "Off"}`;
    if (!state.cursorFx) morphCursor.style.opacity = "0";
  });

  stageShell.addEventListener("mousemove", (e) => {
    if (!state.cursorFx) return;
    const r = stageShell.getBoundingClientRect();
    morphCursor.style.opacity = "1";
    morphCursor.style.left = `${e.clientX - r.left}px`;
    morphCursor.style.top = `${e.clientY - r.top}px`;
    const isInteractive = Boolean(e.target.closest("button, select, canvas#wavyBarCanvas"));
    if (e.target.id === "wavyBarCanvas") {
      morphCursor.style.width = "6px";
      morphCursor.style.height = "26px";
      morphCursor.style.borderRadius = "3px";
    } else if (isInteractive) {
      morphCursor.style.width = "32px";
      morphCursor.style.height = "32px";
      morphCursor.style.borderRadius = "11px";
    } else {
      morphCursor.style.width = "16px";
      morphCursor.style.height = "16px";
      morphCursor.style.borderRadius = "8px";
    }
  });
  stageShell.addEventListener("mouseleave", () => {
    morphCursor.style.opacity = "0";
  });

  // Live Spatial Web Audio toggle
  const audioBtn = document.getElementById("audioToggleBtn");
  audioBtn.addEventListener("click", async () => {
    ensureAudioGraph();
    if (audioCtx && audioCtx.state === "suspended") await audioCtx.resume();
    state.audioOn = !state.audioOn;
    audioBtn.classList.toggle("is-on", state.audioOn);
    audioBtn.textContent = `Audio Preview: ${state.audioOn ? "Live 48kHz" : "Muted"}`;
    syncAudioParams();
  });

  // Screenshot Lightbox
  const lightbox = document.getElementById("lightbox");
  const lightboxImg = document.getElementById("lightboxImg");
  const lightboxCap = document.getElementById("lightboxCaption");
  document.querySelectorAll(".shot-card").forEach((card) => {
    card.addEventListener("click", () => {
      lightboxImg.src = card.dataset.full;
      lightboxImg.alt = card.dataset.caption;
      lightboxCap.textContent = card.dataset.caption;
      lightbox.hidden = false;
    });
  });
  const closeLb = () => {
    lightbox.hidden = true;
    lightboxImg.src = "";
  };
  document.getElementById("lightboxClose").addEventListener("click", closeLb);
  lightbox.addEventListener("click", (e) => {
    if (e.target === lightbox) closeLb();
  });
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && !lightbox.hidden) closeLb();
  });

  // Copy Buttons
  document.querySelectorAll(".copy-btn").forEach((btn) => {
    btn.addEventListener("click", async () => {
      const target = document.getElementById(btn.dataset.copy);
      if (!target) return;
      const orig = btn.textContent;
      try {
        await navigator.clipboard.writeText(target.textContent.trim());
        btn.textContent = "Copied!";
      } catch {
        btn.textContent = "Select & Ctrl+C";
      }
      setTimeout(() => { btn.textContent = orig; }, 1600);
    });
  });

  document.getElementById("copyPromoBtn").addEventListener("click", async () => {
    const txt = document.getElementById("promoSnippet").textContent.trim();
    const btn = document.getElementById("copyPromoBtn");
    const orig = btn.textContent;
    try {
      await navigator.clipboard.writeText(txt);
      btn.textContent = "Copied Share Blurb!";
    } catch {
      btn.textContent = "Ready to Copy";
    }
    setTimeout(() => { btn.textContent = orig; }, 1700);
  });

  document.getElementById("nativeShareBtn").addEventListener("click", async () => {
    const txt = document.getElementById("promoSnippet").textContent.trim();
    const btn = document.getElementById("nativeShareBtn");
    const orig = btn.textContent;
    if (navigator.share) {
      try {
        await navigator.share({
          title: "OxygenMusic v3.0.18 — Free Spatial Music Player",
          text: txt,
          url: "https://github.com/GODDark10251/OxygenMusic",
        });
        return;
      } catch {
        // User cancelled or Web Share declined -> fall back cleanly
      }
    }
    try {
      await navigator.clipboard.writeText(txt);
      btn.textContent = "Link Copied!";
    } catch {
      btn.textContent = "Copy Ready";
    }
    setTimeout(() => { btn.textContent = orig; }, 1700);
  });

  applyTrack(0);
  updateDspReadout();
  requestAnimationFrame(animate);
})();
