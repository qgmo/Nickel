/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.parameter.generic;

import com.google.common.collect.ImmutableSet;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.text.i18n.I18nKeys;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelScanEOFSignal;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.node.parameter.ParameterNode;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.Set;
import java.util.regex.Pattern;

import static moe.qingu.nickel.text.Texts.translation;

/**
 * @author QiguaiAAAA
 */
public final class StringNode<S,B> extends ParameterNode<String,S,B> {
    private final @Nonnull Mode mode;
    private final @Nullable ImmutableSet<String> whitelist;
    private final @Nullable ImmutableSet<String> blacklist;
    private final @Nullable Pattern pattern;

    public StringNode(@Nonnull final String name,
                      @Nonnull final Mode mode,
                      @Nonnull final OptionalMode optional,
                      @Nullable final ICommandNode<? super S,? super B> child,
                      @Nullable final String localizedName,
                      @Nullable final String comment,
                      @Nullable final Set<String> wl,
                      @Nullable final Set<String> bl,
                      @Nullable final Pattern p) {
        super(name, optional, child, localizedName, comment);
        this.mode = mode;
        this.whitelist = wl == null || wl.isEmpty()? null: ImmutableSet.copyOf(wl);
        this.blacklist = bl == null || bl.isEmpty()? null: ImmutableSet.copyOf(bl);
        this.pattern = p;
    }

    public static void checkList(final @Nonnull String str,
                                 final @Nullable ImmutableSet<String> list,
                                 final boolean isBlackList,
                                 final @Nonnull InputReader<?> input) throws NickelException {
        if(list == null) return;
        if(list.contains(str) ^ isBlackList) return;
        input.panic(translation(isBlackList?"nickel.command.parameter.string.invalid.black":"nickel.command.parameter.string.invalid.white")
                .arg(str,String.join(" ", list)));
    }

    public static void checkPattern(final @Nonnull String str,
                                    final @Nullable Pattern pattern,
                                    final @Nonnull InputReader<?> input) throws NickelException{
        if(pattern == null) return;
        if(pattern.matcher(str).matches()) return;
        input.panic(translation("nickel.command.parameter.string.nonMatch",str,pattern.toString()));
    }

    @Nonnull
    @Override
    public Class<String> getTypeClass() {
        return String.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        switch (mode){
            case TOKEN:return I18nKeys.TOKEN;
            case GREED:return I18nKeys.GREED;
            default:return I18nKeys.STRING;
        }
    }

    @Nonnull
    @Override
    public String parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
        final @Nonnull String res = mode.parse(input);
        checkList(res, whitelist, false, input);
        checkList(res, blacklist, true, input);
        checkPattern(res, pattern, input);
        return res;
    }

    @Override
    public void scan(@Nonnull final InputReader<? extends S> input) throws NickelException, NickelScanEOFSignal {
        mode.scan(input);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        if(!input.canRead()) return ClaimResult.UNKNOWN;
        if(whitelist == null) return ClaimResult.YES;
        return mode.claim(input, whitelist);
    }

    @Nonnull
    public static StringBuilder escape(@Nonnull final String str){
        final StringBuilder builder = new StringBuilder();
        str.codePoints().forEach(cp ->{
            final String escape = escape(cp);
            if(escape != null) builder.append(escape);
            else builder.appendCodePoint(cp);
        });
        return builder;
    }

    public static @Nullable String escape(final int cp){
        switch (cp) {
            case '\\': return "\\\\";
            case '\u001B': return "\\e";
            case '\b': return "\\b";
            case '\f': return "\\f";
            case '\n': return "\\n";
            case '\t': return "\\t";
            case '\r': return "\\r";
            case '"': return "\\\"";
            case '\u0007': return "\\a";
            case '\u000B': return "\\v";
            default: return null;
        }
    }

    public enum Mode{
        STRING{
            @Nonnull
            @Override
            public final String parse(@Nonnull final InputReader<?> input) throws NickelException {
                final String res = input.readString();
                if(input.canRead() && !Character.isWhitespace(input.peek())) input.panic(input.getCursor(),I18nKeys.Syntax.NO_SPLIT);
                return res;
            }

            @Override
            public final void scan(@Nonnull final InputReader<?> input) throws NickelException, NickelScanEOFSignal {
                input.scanString();
                if(input.canRead() && !Character.isWhitespace(input.peek())) input.panic(input.getCursor(),I18nKeys.Syntax.NO_SPLIT);
            }

            @Nonnull
            @Override
            public final ClaimResult claim(@Nonnull final InputReader<?> input, @Nonnull final ImmutableSet<String> whitelist) {
                final int first = input.peek();
                if(first != '"' && first != '\'') return TOKEN.claim(input, whitelist);
                else return ClaimResult.YES; //todo: 太麻烦了，以后再说
            }
        },
        TOKEN{
            @Nonnull
            @Override
            public String parse(@Nonnull final InputReader<?> input) throws NickelException {
                return input.readToken();
            }

            @Override
            public void scan(@Nonnull final InputReader<?> input) throws NickelException, NickelScanEOFSignal {
                input.skipContents();
            }

            @Nonnull
            @Override
            public final ClaimResult claim(@Nonnull final InputReader<?> input, @Nonnull final ImmutableSet<String> whitelist) {
                final String t = input.readToken();
                if(input.canRead()){
                    for (final String w:whitelist) if(w.equals(t)) return ClaimResult.YES;
                }else for(final String w:whitelist) if(w.startsWith(t)) return ClaimResult.MAYBE;
                return ClaimResult.NO;
            }
        },
        GREED{
            @Nonnull
            @Override
            public String parse(@Nonnull final InputReader<?> input) throws NickelException {
                return input.readRemaining();
            }

            @Override
            public void scan(@Nonnull final InputReader<?> input) {
                input.setCursor(input.getLength());
            }

            @Nonnull
            @Override
            public ClaimResult claim(@Nonnull final InputReader<?> input, @Nonnull final ImmutableSet<String> whitelist) {
                final String t = input.readRemaining();
                for(final String w:whitelist) if(w.startsWith(t)) return ClaimResult.MAYBE;
                return ClaimResult.NO;
            }
        };

        @Nonnull
        public abstract String parse(final @Nonnull InputReader<?> input) throws NickelException;

        public abstract void scan(final @Nonnull InputReader<?> input) throws NickelException,NickelScanEOFSignal;

        @Nonnull
        public abstract ClaimResult claim(final @Nonnull InputReader<?> input, final @Nonnull ImmutableSet<String> whitelist);
    }
}
